-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.Transform
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::meet]: loop body 1:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.meet_loop0_loop0.body
  (slots : Slice moulin_core.field.Fp) (length : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some s =>
    let i ← length * s
    let i1 ← i + u
    let f ← Slice.index_usize slots i1
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) column
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v s
    let v1 := index_mut_back f
    let column1 := deref_mut_back v1
    ok (cont (iter1, column1))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::meet]: loop 1:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.meet_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : Slice moulin_core.field.Fp)
  (length : Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (u : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, column1) => paley.Paley.meet_loop0_loop0.body slots length u
      iter1 column1)
    (iter, column)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::meet]: loop body 2:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.meet_loop0_loop1.body
  (self : paley.Paley) (v : alloc.vec.Vec moulin_core.field.Fp)
  (length : Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (u : Std.Usize) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some t =>
    let i ← «at» - t
    let i1 ← «at» - t
    let i2 ← i1 + self.pieces
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i, «end» := i2 }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) column
    let s1 := alloc.vec.Vec.deref v1
    let f ← moulin_core.field.Fp.dot s s1
    let i3 ← length * t
    let i4 ← i3 + u
    let s2 ← Slice.update slots i4 f
    ok (cont (iter1, s2))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::meet]: loop 2:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.meet_loop0_loop1
  (self : paley.Paley) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) (slots : Slice moulin_core.field.Fp)
  (length : Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (u : Std.Usize) («at» : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, slots1) => paley.Paley.meet_loop0_loop1.body self v length
      column u «at» iter1 slots1)
    (iter, slots)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::meet]: loop body 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.meet_loop0.body
  (self : paley.Paley) (v : alloc.vec.Vec moulin_core.field.Fp)
  (length : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots : Slice moulin_core.field.Fp)
  (column : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some u =>
    let column1 ←
      paley.Paley.meet_loop0_loop0 { start := 0#usize, «end» := self.pieces }
        slots length column u
    let i ← 2#usize * self.pieces
    let i1 ← i - 1#usize
    let i2 ← i1 * u
    let i3 ← i2 + self.pieces
    let «at» ← i3 - 1#usize
    let slots1 ←
      paley.Paley.meet_loop0_loop1 self
        { start := 0#usize, «end» := self.pieces } v slots length column1 u
        «at»
    ok (cont (iter1, slots1, column1))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::meet]: loop 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.meet_loop0
  (self : paley.Paley) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) (slots : Slice moulin_core.field.Fp)
  (length : Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, slots1, column1) => paley.Paley.meet_loop0.body self v length
      iter1 slots1 column1)
    (iter, slots, column)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::meet]:
    Source: 'moulin/lines/src/paley.rs' -/
def _root_.moulin_lines.paley.Paley.meet
  (self : paley.Paley) (slots : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let length ← transform.Transform.length self.transform
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO self.pieces
  let column ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  paley.Paley.meet_loop0 self { start := 0#usize, «end» := length }
    self.windows slots length column

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::correlate]: loop body 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.correlate_loop0.body
  (x : Slice moulin_core.field.Fp) (length : Std.Usize) (piece : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some j =>
    let f ← Slice.index_usize x j
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
    let i ← j / piece
    let i1 ← length * i
    let i2 ← j % piece
    let i3 ← i1 + i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i3
    let v1 := index_mut_back f
    let slots1 := deref_mut_back v1
    ok (cont (iter1, slots1))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::correlate]: loop 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.correlate_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (length : Std.Usize) (piece : Std.Usize)
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, slots1) => paley.Paley.correlate_loop0.body x length piece
      iter1 slots1)
    (iter, slots)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::correlate]: loop body 1:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.correlate_loop1.body
  (t : transform.Transform) (length : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
    let i ← length * s
    let i1 ← s + 1#usize
    let i2 ← length * i1
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i, «end» := i2 }
    let s2 ← transform.Transform.forward t s1
    let v1 := index_mut_back s2
    let slots1 := deref_mut_back v1
    ok (cont (iter1, slots1))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::correlate]: loop 1:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.correlate_loop1
  (iter : core.ops.range.Range Std.Usize) (t : transform.Transform)
  (length : Std.Usize)
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, slots1) => paley.Paley.correlate_loop1.body t length iter1
      slots1)
    (iter, slots)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::correlate]: loop body 2:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.correlate_loop2.body
  (t : transform.Transform) (length : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some t1 =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
    let i ← length * t1
    let i1 ← t1 + 1#usize
    let i2 ← length * i1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i, «end» := i2 }
    let s1 ← transform.Transform.backward t s
    let v1 := index_mut_back s1
    let slots1 := deref_mut_back v1
    ok (cont (iter1, slots1))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::correlate]: loop 2:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.correlate_loop2
  (iter : core.ops.range.Range Std.Usize) (t : transform.Transform)
  (length : Std.Usize)
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, slots1) => paley.Paley.correlate_loop2.body t length iter1
      slots1)
    (iter, slots)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::correlate]:
    Source: 'moulin/lines/src/paley.rs' -/
def _root_.moulin_lines.paley.Paley.correlate
  (self : paley.Paley) (x : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let length ← transform.Transform.length self.transform
  let piece ← length / 2#usize
  let i ← length * self.pieces
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let slots ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len x
  let slots1 ←
    paley.Paley.correlate_loop0 { start := 0#usize, «end» := i1 } x length
      piece slots
  let slots2 ←
    paley.Paley.correlate_loop1 { start := 0#usize, «end» := self.pieces }
      self.transform length slots1
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots2
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← paley.Paley.meet self s
  let v2 := deref_mut_back1 s1
  let slots3 := deref_mut_back v2
  paley.Paley.correlate_loop2 { start := 0#usize, «end» := self.pieces }
    self.transform length slots3

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::skew]: loop body 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.skew_loop.body
  (x : Slice moulin_core.field.Fp)
  (sums1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (piece : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v 0#usize
    let i1 ← i + 1#usize
    let f1 ← Slice.index_usize x i1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 0#usize
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) sums1
    let i2 ← 2#usize * piece
    let i3 ← i / piece
    let i4 ← i2 * i3
    let i5 ← i4 + piece
    let i6 ← i5 - 1#usize
    let i7 ← i % piece
    let i8 ← i6 + i7
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i8
    let f4 ← Slice.index_usize x 0#usize
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f3 f4
    let v3 := index_mut_back f2
    let out1 := deref_mut_back v3
    let (v4, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out1
    let i9 ← i + 1#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v4 i9
    let v5 := index_mut_back1 f5
    let out2 := deref_mut_back1 v5
    ok (cont (iter1, out2))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::skew]: loop 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.skew_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (sums1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (piece : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => paley.Paley.skew_loop.body x sums1 piece iter1 out1)
    (iter, out)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::skew]:
    Source: 'moulin/lines/src/paley.rs' -/
def _root_.moulin_lines.paley.Paley.skew
  (self : paley.Paley) (x : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len x
  massert (i = self.order)
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp) x
      { start := 1#usize }
  let sums1 ← paley.Paley.correlate self s
  let i1 ← transform.Transform.length self.transform
  let piece ← i1 / 2#usize
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO self.order
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i2 ← self.order - 1#usize
  paley.Paley.skew_loop { start := 0#usize, «end» := i2 } x sums1 piece out

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::apply]: loop body 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.apply_loop.body
  (x : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize x i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i
    let v2 := index_mut_back f2
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::apply]: loop 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.apply_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => paley.Paley.apply_loop.body x iter1 out1)
    (iter, out)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::apply]:
    Source: 'moulin/lines/src/paley.rs' -/
def _root_.moulin_lines.paley.Paley.apply
  (self : paley.Paley) (x : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let out ← paley.Paley.skew self x
  paley.Paley.apply_loop { start := 0#usize, «end» := self.order } x out

/-- [moulin_lines::paley::character]: loop body 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.character_loop.body
  (prime : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (chi : alloc.vec.Vec Std.I8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I8)) (alloc.vec.Vec Std.I8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done chi)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← lift (UScalar.cast .U64 i)
    let i3 ← i1 * i2
    let i4 ← lift (UScalar.cast .U64 prime)
    let i5 ← i3 % i4
    let i6 ← lift (UScalar.cast .Usize i5)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I8)
        chi i6
    let chi1 := index_mut_back 1#i8
    ok (cont (iter1, chi1))

/-- [moulin_lines::paley::character]: loop 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.character_loop
  (iter : core.ops.range.Range Std.Usize) (prime : Std.Usize)
  (chi : alloc.vec.Vec Std.I8) :
  Result (alloc.vec.Vec Std.I8)
  := do
  loop
    (fun (iter1, chi1) => paley.character_loop.body prime iter1 chi1)
    (iter, chi)

/-- [moulin_lines::paley::character]:
    Source: 'moulin/lines/src/paley.rs' -/
def _root_.moulin_lines.paley.character (prime : Std.Usize) : Result (alloc.vec.Vec Std.I8) := do
  let chi ← alloc.vec.from_elem core.clone.CloneI8 (-1)#i8 prime
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I8) chi
      0#usize
  let i ← prime / 2#usize
  let i1 ← i + 1#usize
  let chi1 := index_mut_back 0#i8
  paley.character_loop { start := 1#usize, «end» := i1 } prime chi1

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::with_piece]: loop body 1:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.with_piece_loop0_loop0.body
  (piece : Std.Usize) (prime : Std.Usize) (chi : alloc.vec.Vec Std.I8)
  (lift1 : Std.Usize) (e : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (window : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done window)
  | some u =>
    let i ← e * piece
    let i1 ← lift1 + i
    let i2 ← i1 - u
    let i3 ← i2 % prime
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I8) chi i3
    let i5 ← lift (IScalar.cast .I64 i4)
    let f ← moulin_core.field.Fp.from_i64 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) window u
    let window1 := index_mut_back f
    ok (cont (iter1, window1))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::with_piece]: loop 1:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.with_piece_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (piece : Std.Usize)
  (prime : Std.Usize) (chi : alloc.vec.Vec Std.I8) (lift1 : Std.Usize)
  (window : alloc.vec.Vec moulin_core.field.Fp) (e : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, window1) => paley.Paley.with_piece_loop0_loop0.body piece
      prime chi lift1 e iter1 window1)
    (iter, window)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::with_piece]: loop body 2:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.with_piece_loop0_loop1.body
  (count : Std.Usize) (scale : moulin_core.field.Fp)
  (window : alloc.vec.Vec moulin_core.field.Fp) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (windows : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done windows)
  | some u =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) window u
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul scale f
    let i ← count * u
    let i1 ← i + e
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) windows i1
    let windows1 := index_mut_back f1
    ok (cont (iter1, windows1))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::with_piece]: loop 2:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.with_piece_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (scale : moulin_core.field.Fp) (windows : alloc.vec.Vec moulin_core.field.Fp)
  (window : alloc.vec.Vec moulin_core.field.Fp) (e : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, windows1) => paley.Paley.with_piece_loop0_loop1.body count
      scale window e iter1 windows1)
    (iter, windows)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::with_piece]: loop body 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.paley.Paley.with_piece_loop0.body
  (piece : Std.Usize) (prime : Std.Usize) (transform1 : transform.Transform)
  (chi : alloc.vec.Vec Std.I8) (count : Std.Usize)
  (scale : moulin_core.field.Fp) (lift1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (windows : alloc.vec.Vec moulin_core.field.Fp)
  (window : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec moulin_core.field.Fp))
    (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done windows)
  | some e =>
    let i ← 2#usize * piece
    let window1 ←
      paley.Paley.with_piece_loop0_loop0 { start := 0#usize, «end» := i } piece
        prime chi lift1 window e
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut window1)
    let s1 ← transform.Transform.forward transform1 s
    let i1 ← 2#usize * piece
    let window2 := deref_mut_back s1
    let windows1 ←
      paley.Paley.with_piece_loop0_loop1 { start := 0#usize, «end» := i1 }
        count scale windows window2 e
    ok (cont (iter1, windows1, window2))

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::with_piece]: loop 0:
    Source: 'moulin/lines/src/paley.rs' -/
@[rust_loop]
def _root_.moulin_lines.paley.Paley.with_piece_loop0
  (iter : core.ops.range.Range Std.Usize) (piece : Std.Usize)
  (prime : Std.Usize) (transform1 : transform.Transform)
  (chi : alloc.vec.Vec Std.I8) (count : Std.Usize)
  (scale : moulin_core.field.Fp) (lift1 : Std.Usize)
  (windows : alloc.vec.Vec moulin_core.field.Fp)
  (window : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, windows1, window1) => paley.Paley.with_piece_loop0.body piece
      prime transform1 chi count scale lift1 iter1 windows1 window1)
    (iter, windows, window)

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::with_piece]:
    Source: 'moulin/lines/src/paley.rs' -/
def _root_.moulin_lines.paley.Paley.with_piece
  (order : Std.Usize) (piece : Std.Usize) : Result paley.Paley := do
  massert (order >= 4#usize)
  let i ← order % 4#usize
  massert (i = 0#usize)
  let prime ← order - 1#usize
  let i1 ← 2#usize * piece
  let transform1 ← transform.Transform.new i1
  let chi ← paley.character prime
  let i2 ← prime + piece
  let i3 ← i2 - 1#usize
  let pieces ← i3 / piece
  let i4 ← 2#usize * pieces
  let count ← i4 - 1#usize
  let i5 ← lift (UScalar.cast .U64 piece)
  let i6 ← 2#u64 * i5
  let f ← moulin_core.field.Fp.reduce i6
  let scale ← moulin_core.field.Fp.inv f
  let i7 ← pieces * piece
  let i8 ← i7 / prime
  let i9 ← i8 + 1#usize
  let i10 ← i9 * prime
  let i11 ← pieces * piece
  let i12 ← i10 - i11
  let i13 ← 2#usize * piece
  let i14 ← i12 + i13
  let lift1 ← i14 - 1#usize
  let i15 ← 2#usize * piece
  let i16 ← i15 * count
  let windows ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i16
  let i17 ← 2#usize * piece
  let window ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i17
  let windows1 ←
    paley.Paley.with_piece_loop0 { start := 0#usize, «end» := count } piece
      prime transform1 chi count scale lift1 windows window
  ok { order, pieces, transform := transform1, windows := windows1 }

/-- [moulin_lines::paley::PIECE]
    Source: 'moulin/lines/src/paley.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.paley.PIECE : Result Std.Usize := 1#usize <<< 15#i32

/-- [moulin_lines::paley::{moulin_lines::paley::Paley}::new]:
    Source: 'moulin/lines/src/paley.rs' -/
def _root_.moulin_lines.paley.Paley.new (order : Std.Usize) : Result paley.Paley := do
  let i ← paley.PIECE
  paley.Paley.with_piece order i

end moulin_lines
