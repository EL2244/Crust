-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.PackedLayout
import Rust.MoulinLines.Funs.PackedMod
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::new]:
    Source: 'moulin/lines/src/packed/desk.rs' -/
def _root_.moulin_lines.packed.desk.Desk.new
  (l : packed.layout.Layout) : Result packed.desk.Desk := do
  ok
    {
      l,
      covers :=
        (Array.make 2#usize [
          alloc.vec.Vec.new moulin_core.field.Fp, alloc.vec.Vec.new
          moulin_core.field.Fp
          ])
    }

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::read]: loop body 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.Desk.read_loop0.body
  (n : Std.Usize) (messages : Slice moulin_majority.wire.Cut)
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
    let i1 ← packed.shown_at n
    let i2 ← 2#usize * i1
    let s ← moulin_majority.wire.Cut.at c i2
    let rows1 ←
      moulin_core.pack.read_into
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s rows
    ok (cont (iter1, rows1))

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::read]: loop 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.Desk.read_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (messages : Slice moulin_majority.wire.Cut)
  (rows : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, rows1) => packed.desk.Desk.read_loop0.body n messages iter1
      rows1)
    (iter, rows)

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::read]: loop body 2:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.Desk.read_loop1_loop0.body
  (a : Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize) (i : Std.Usize)
  (i1 : Std.Usize) (j : Std.Usize) (deal : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some s =>
    let i2 ← i * j
    let i3 ← i2 + s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values i3
    let v ← Array.index_usize a deal
    let i4 ← s - 1#usize
    let i5 ← i1 * i4
    let i6 ← «at» + i5
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i6
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let i7 ← i * j
    let i8 ← i7 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values i8
    let values1 := index_mut_back f2
    ok (cont (iter1, values1))

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::read]: loop 2:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.Desk.read_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize) (i : Std.Usize)
  (i1 : Std.Usize) (values : alloc.vec.Vec moulin_core.field.Fp)
  (j : Std.Usize) (deal : Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => packed.desk.Desk.read_loop1_loop0.body a i i1 j
      deal «at» iter1 values1)
    (iter, values)

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::read]: loop body 1:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.Desk.read_loop1.body
  (a : Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize) (n : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (a1 : Array Std.Usize 2#usize)
  (a2 : Array Std.Usize 3#usize) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some j =>
    let a3 ←
      packed.layout.Layout.cover_of
        {
          k := i,
          d := i1,
          groups := i2,
          lines := i3,
          b := i4,
          width := i5,
          roots := i6,
          tied := i7,
          each := i8,
          candidates := i9,
          pieces := a1,
          counts := a2
        } n start j
    let deal ← Array.index_usize a3 0#usize
    let cover ← Array.index_usize a3 1#usize
    let i10 ← i - 1#usize
    let i11 ← i5 * i10
    let i12 ← cover / i5
    let i13 ← i11 * i12
    let i14 ← cover % i5
    let «at» ← i13 + i14
    let values1 ←
      packed.desk.Desk.read_loop1_loop0 { start := 1#usize, «end» := i } a i i5
        values j deal «at»
    ok (cont (iter1, values1))

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::read]: loop 1:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.Desk.read_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize) (n : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (a1 : Array Std.Usize 2#usize)
  (a2 : Array Std.Usize 3#usize) (start : Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => packed.desk.Desk.read_loop1.body a n i i1 i2 i3 i4
      i5 i6 i7 i8 i9 a1 a2 start iter1 values1)
    (iter, values)

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::read]:
    Source: 'moulin/lines/src/packed/desk.rs' -/
def _root_.moulin_lines.packed.desk.Desk.read
  (self : packed.desk.Desk) (e : moulin_majority.prepare.Early) (n : Std.Usize)
  (messages : Slice moulin_majority.wire.Cut) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let count ← packed.layout.Layout.shown self.l n
  let start ← packed.layout.Layout.start self.l n
  let i := Slice.len messages
  let rows ←
    packed.desk.Desk.read_loop0 { start := 0#usize, «end» := i } n messages
      (alloc.vec.Vec.new moulin_core.field.Fp)
  let s := alloc.vec.Vec.deref e.ch.group.old
  let nodes ←
    moulin_core.shamir.numbers
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let i1 ← self.l.k * count
  let values ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i1
  let s1 := alloc.vec.Vec.deref rows
  let s2 := alloc.vec.Vec.deref nodes
  let i2 := alloc.vec.Vec.len nodes
  let v ←
    packed.layout.slots moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      0#usize self.l.k
  let s3 := alloc.vec.Vec.deref v
  let v1 ←
    packed.layout.weights moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
      i2 s3
  let s4 := alloc.vec.Vec.deref v1
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
  let s6 ←
    moulin_core.shamir.mix moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
      count s4 s5 (Array.make 2#usize [ self.l.k, 1#usize ])
  let values1 := deref_mut_back s6
  packed.desk.Desk.read_loop1 { start := 0#usize, «end» := count } self.covers
    n self.l.k self.l.d self.l.groups self.l.lines self.l.b self.l.width
    self.l.roots self.l.tied self.l.each self.l.candidates self.l.pieces
    self.l.counts start values1

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::mixed]: loop body 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.Desk.mixed_loop.body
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

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::mixed]: loop 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.Desk.mixed_loop
  (iter : core.ops.range.Range Std.Usize)
  (told : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (rows : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, rows1) => packed.desk.Desk.mixed_loop.body told iter1 rows1)
    (iter, rows)

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::mixed]:
    Source: 'moulin/lines/src/packed/desk.rs' -/
def _root_.moulin_lines.packed.desk.Desk.mixed
  (self : packed.desk.Desk) (group : moulin_majority.group.Group)
  (told : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.field.Fp)) told 0#usize
  let length := alloc.vec.Vec.len v
  let i := alloc.vec.Vec.len told
  let rows ←
    packed.desk.Desk.mixed_loop { start := 0#usize, «end» := i } told
      (alloc.vec.Vec.new moulin_core.field.Fp)
  let i1 ← self.l.width * length
  let out ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i1
  let s := alloc.vec.Vec.deref rows
  let s1 := alloc.vec.Vec.deref group.old
  let v1 ←
    moulin_majority.deal.vandermonde
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1 self.l.width
  let s2 := alloc.vec.Vec.deref v1
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s4 ←
    moulin_core.shamir.mix moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
      length s2 s3 (Array.make 2#usize [ self.l.width, 1#usize ])
  ok (deref_mut_back s4)

/-- [moulin_lines::packed::desk::roots]: loop body 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.roots_loop.body
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (squares : alloc.vec.Vec moulin_core.field.Fp) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × Bool) ((alloc.vec.Vec moulin_core.field.Fp) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (squares, all))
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
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) squares n
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) inverses n
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) squares n
    let squares1 := index_mut_back f2
    ok (cont (iter1, squares1, all1))

/-- [moulin_lines::packed::desk::roots]: loop 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.roots_loop
  (iter : core.ops.range.Range Std.Usize)
  (squares : alloc.vec.Vec moulin_core.field.Fp)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) (all : Bool) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × Bool)
  := do
  loop
    (fun (iter1, squares1, all1) => packed.desk.roots_loop.body inverses iter1
      squares1 all1)
    (iter, squares, all)

/-- [moulin_lines::packed::desk::roots]:
    Source: 'moulin/lines/src/packed/desk.rs' -/
def _root_.moulin_lines.packed.desk.roots
  (squares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (Option (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let s := alloc.vec.Vec.deref squares
  let inverses ← moulin_core.field.Fp.inverse_roots s
  let i := alloc.vec.Vec.len squares
  let (squares1, all) ←
    packed.desk.roots_loop { start := 0#usize, «end» := i } squares inverses
      true
  if all
  then ok (some squares1)
  else ok none

/-- [moulin_lines::packed::desk::share]: loop body 1:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.share_loop0_loop0.body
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

/-- [moulin_lines::packed::desk::share]: loop 1:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.share_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (all : alloc.vec.Vec moulin_core.field.Fp) («class» : Std.Usize)
  (nodes : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, nodes1) => packed.desk.share_loop0_loop0.body m all «class»
      iter1 nodes1)
    (iter, nodes)

/-- [moulin_lines::packed::desk::share]: loop body 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.share_loop0.body
  (group : moulin_majority.group.Group) (count : Std.Usize) (m : Std.Usize)
  (all : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))))
    (moulin_majority.group.Group × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group, table))
  | some «class» =>
    let nodes ←
      packed.layout.slots moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        0#usize count
    let nodes1 ←
      packed.desk.share_loop0_loop0 { start := 0#usize, «end» := group.f } m
        all «class» nodes
    let s := alloc.vec.Vec.deref nodes1
    let s1 := alloc.vec.Vec.deref all
    let v ←
      packed.layout.weights moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
        count s1
    let table1 ← alloc.vec.Vec.push table v
    ok (cont (iter1, table1))

/-- [moulin_lines::packed::desk::share]: loop 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.share_loop0
  (iter : core.ops.range.Range Std.Usize) (group : moulin_majority.group.Group)
  (count : Std.Usize) (m : Std.Usize)
  (all : alloc.vec.Vec moulin_core.field.Fp)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  :
  Result (moulin_majority.group.Group × (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  loop
    (fun (iter1, table1) => packed.desk.share_loop0.body group count m all
      iter1 table1)
    (iter, table)

/-- [moulin_lines::packed::desk::share]: loop body 3:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.share_loop1_loop0.body
  (group : moulin_majority.group.Group) (count : Std.Usize)
  (y : Slice moulin_core.field.Fp) (m : Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (moulin_majority.group.Group × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group, points))
  | some g =>
    let i ← packed.layout.rank j g m
    if i >= group.f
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

/-- [moulin_lines::packed::desk::share]: loop 3:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.share_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (group : moulin_majority.group.Group)
  (count : Std.Usize) (y : Slice moulin_core.field.Fp) (m : Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  (j : Std.Usize) (points : alloc.vec.Vec moulin_core.field.Fp) :
  Result (moulin_majority.group.Group × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, points1) => packed.desk.share_loop1_loop0.body group count y m
      table j iter1 points1)
    (iter, points)

/-- [moulin_lines::packed::desk::share]: loop body 2:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.share_loop1.body
  (count : Std.Usize) (y : Slice moulin_core.field.Fp)
  (side : alloc.vec.Vec Std.Usize) (m : Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  (iter : core.ops.range.Range Std.Usize) (group : moulin_majority.group.Group)
  (given : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_majority.group.Group × (Slice (alloc.vec.Vec Std.U8))) (Slice
    (alloc.vec.Vec Std.U8)))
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
    let (group1, points1) ←
      packed.desk.share_loop1_loop0 { start := 0#usize, «end» := i3 } group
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
    ok (cont (iter1, group1, s2))

/-- [moulin_lines::packed::desk::share]: loop 2:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.share_loop1
  (iter : core.ops.range.Range Std.Usize) (group : moulin_majority.group.Group)
  (count : Std.Usize) (y : Slice moulin_core.field.Fp)
  (given : Slice (alloc.vec.Vec Std.U8)) (side : alloc.vec.Vec Std.Usize)
  (m : Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, group1, given1) => packed.desk.share_loop1.body count y side m
      table iter1 group1 given1)
    (iter, group, given)

/-- [moulin_lines::packed::desk::share]:
    Source: 'moulin/lines/src/packed/desk.rs' -/
def _root_.moulin_lines.packed.desk.share
  (group : moulin_majority.group.Group) (l : packed.layout.Layout)
  (v : Std.Usize) (count : Std.Usize) (y : Slice moulin_core.field.Fp)
  (given : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let (side, _) ← packed.layout.Layout.side l group v
  let m := alloc.vec.Vec.len side
  let s := alloc.vec.Vec.deref side
  let v1 ← moulin_majority.group.Group.points group s
  let s1 := alloc.vec.Vec.deref v1
  let all ←
    moulin_core.shamir.numbers
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
  let (group1, table) ←
    packed.desk.share_loop0 { start := 0#usize, «end» := m } group count m all
      (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  packed.desk.share_loop1 { start := 0#usize, «end» := m } group1 count y given
    side m table

/-- [moulin_lines::packed::desk::told]: loop body 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.told_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (forms : Slice (alloc.vec.Vec moulin_core.pack.Vector)) (v : Std.Usize)
  (messages : Slice moulin_majority.wire.Cut)
  (iter : core.ops.range.Range Std.Usize)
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
    let s1 ← moulin_majority.wire.Cut.at c 0#usize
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

/-- [moulin_lines::packed::desk::told]: loop 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.told_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (forms : Slice (alloc.vec.Vec moulin_core.pack.Vector)) (v : Std.Usize)
  (messages : Slice moulin_majority.wire.Cut)
  (told : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, told1) => packed.desk.told_loop.body
      moulin_corefieldScalarInst forms v messages iter1 told1)
    (iter, told)

/-- [moulin_lines::packed::desk::told]:
    Source: 'moulin/lines/src/packed/desk.rs' -/
def _root_.moulin_lines.packed.desk.told
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (forms : Slice (alloc.vec.Vec moulin_core.pack.Vector)) (v : Std.Usize)
  (messages : Slice moulin_majority.wire.Cut) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  let i := Slice.len messages
  let told := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i
  let i1 := Slice.len messages
  packed.desk.told_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } forms v messages told

/-- [moulin_lines::packed::desk::sums_for]: loop body 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.sums_for_loop0.body
  (j : Std.Usize) (side : alloc.vec.Vec Std.Usize) («open» : Std.Usize)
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
    if i1 < «open»
    then
      let dealings1 ← alloc.vec.Vec.push dealings g
      ok (cont (iter1, dealings1))
    else ok (cont (iter1, dealings))

/-- [moulin_lines::packed::desk::sums_for]: loop 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.sums_for_loop0
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  (side : alloc.vec.Vec Std.Usize) («open» : Std.Usize)
  (dealings : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, dealings1) => packed.desk.sums_for_loop0.body j side «open»
      iter1 dealings1)
    (iter, dealings)

/-- [moulin_lines::packed::desk::sums_for]: loop body 2:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.sums_for_loop1_loop0.body
  {F : Type} (j : Std.Usize) (told : Slice (alloc.vec.Vec F))
  (side : alloc.vec.Vec Std.Usize) («open» : Std.Usize)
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
    let b ← packed.layout.tells «at» j i1 i2 «open»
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

/-- [moulin_lines::packed::desk::sums_for]: loop 2:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.sums_for_loop1_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  (told : Slice (alloc.vec.Vec F)) (next : Slice Std.Usize)
  (side : alloc.vec.Vec Std.Usize) («open» : Std.Usize)
  (dealings : alloc.vec.Vec Std.Usize) (rows : alloc.vec.Vec F) (i : Std.Usize)
  («at» : Std.Usize) :
  Result ((Slice Std.Usize) × (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, next1, rows1) => packed.desk.sums_for_loop1_loop0.body j told
      side «open» dealings i «at» iter1 next1 rows1)
    (iter, next, rows)

/-- [moulin_lines::packed::desk::sums_for]: loop body 1:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.sums_for_loop1.body
  {F : Type} (j : Std.Usize) (told : Slice (alloc.vec.Vec F))
  (side : alloc.vec.Vec Std.Usize) («open» : Std.Usize)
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
    let «at» ← moulin_majority.group.position s i
    let i1 := alloc.vec.Vec.len dealings
    let (next1, rows1) ←
      packed.desk.sums_for_loop1_loop0 { start := 0#usize, «end» := i1 } j told
        next side «open» dealings rows i «at»
    ok (cont (iter1, next1, rows1))

/-- [moulin_lines::packed::desk::sums_for]: loop 1:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.sums_for_loop1
  {F : Type} (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  (told : Slice (alloc.vec.Vec F)) (next : Slice Std.Usize)
  (side : alloc.vec.Vec Std.Usize) («open» : Std.Usize)
  (dealings : alloc.vec.Vec Std.Usize) (rows : alloc.vec.Vec F) :
  Result ((Slice Std.Usize) × (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, next1, rows1) => packed.desk.sums_for_loop1.body j told side
      «open» dealings iter1 next1 rows1)
    (iter, next, rows)

/-- [moulin_lines::packed::desk::sums_for]:
    Source: 'moulin/lines/src/packed/desk.rs' -/
def _root_.moulin_lines.packed.desk.sums_for
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (group : moulin_majority.group.Group) (l : packed.layout.Layout)
  (v : Std.Usize) (j : Std.Usize) (told : Slice (alloc.vec.Vec F))
  (next : Slice Std.Usize) :
  Result ((alloc.vec.Vec F) × (Slice Std.Usize))
  := do
  let (side, «open») ← packed.layout.Layout.side l group v
  let i ← Array.index_usize l.counts v
  let i1 ← moulin_majority.deal.per i l.width
  let dealings ←
    packed.desk.sums_for_loop0 { start := 0#usize, «end» := i1 } j side «open»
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
      side «open» dealings rows
  let i6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) side
      j
  let v1 ← packed.layout.Layout.got l group 2#usize v i6
  let i7 := alloc.vec.Vec.len v1
  let t1 ← moulin_corefieldScalarInst.ZERO
  let out ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t1 i7
  let s := alloc.vec.Vec.deref rows1
  let i8 := alloc.vec.Vec.len dealings
  let s1 := alloc.vec.Vec.deref group.old
  let v2 ←
    moulin_majority.deal.vandermonde moulin_corefieldScalarInst s1 l.width
  let s2 := alloc.vec.Vec.deref v2
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s4 ←
    moulin_core.shamir.mix moulin_corefieldScalarInst s i8 s2 s3
      (Array.make 2#usize [ l.width, 1#usize ])
  let out1 := deref_mut_back s4
  ok (out1, next1)

/-- [moulin_lines::packed::desk::sums]: loop body 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.sums_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (g : moulin_majority.group.Group) (l : packed.layout.Layout) (v : Std.Usize)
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

/-- [moulin_lines::packed::desk::sums]: loop 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.sums_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (g : moulin_majority.group.Group)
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

/-- [moulin_lines::packed::desk::sums]:
    Source: 'moulin/lines/src/packed/desk.rs' -/
def _root_.moulin_lines.packed.desk.sums
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (e : moulin_majority.prepare.Early) (l : packed.layout.Layout)
  (v : Std.Usize) (messages : Slice moulin_majority.wire.Cut)
  (given : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let s ← moulin_majority.channel.Channel.impl.fields e.ch
  let f ← Slice.index_usize s 0#usize
  let s1 := alloc.vec.Vec.deref f.entry
  let told ← packed.desk.told moulin_corefieldScalarInst s1 v messages
  let (side, _) ← packed.layout.Layout.side l e.ch.group v
  let i := alloc.vec.Vec.len told
  let next ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
  let i1 := alloc.vec.Vec.len side
  packed.desk.sums_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } e.ch.group l v given told side next

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::give]: loop body 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.desk.Desk.give_loop.body
  (messages : Slice moulin_majority.wire.Cut)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let c ← Slice.index_usize messages i
    let i1 ← 2#usize * packed.LATE_FIELD
    let s ← moulin_majority.wire.Cut.at c i1
    let v ←
      moulin_core.pack.read_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, rows1))

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::give]: loop 0:
    Source: 'moulin/lines/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.desk.Desk.give_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice moulin_majority.wire.Cut)
  (rows : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, rows1) => packed.desk.Desk.give_loop.body messages iter1
      rows1)
    (iter, rows)

/-- [moulin_lines::packed::desk::{moulin_lines::packed::desk::Desk}::give]:
    Source: 'moulin/lines/src/packed/desk.rs' -/
def _root_.moulin_lines.packed.desk.Desk.give
  (self : packed.desk.Desk) (e : moulin_majority.prepare.Early) (n : Std.Usize)
  (messages : Slice moulin_majority.wire.Cut) :
  Result ((Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))) × packed.desk.Desk)
  := do
  if n < 2#usize
  then
    ok (some (alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new (alloc.vec.Vec
      Std.U8)), self)
  else
    if n > packed.layout.RESULTS
    then
      ok (some (alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8)), self)
    else
      let i ← moulin_majority.group.Group.size e.ch.group
      let given ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) i
      if n = 2#usize
      then
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut given)
        let s1 ←
          packed.desk.sums moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e
            self.l 0#usize messages s
        let given1 := deref_mut_back s1
        let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut given1)
        let s3 ←
          packed.desk.sums moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e
            self.l 1#usize messages s2
        let given2 := deref_mut_back1 s3
        let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut given2)
        let s5 ←
          packed.desk.sums moulin_core.field.Fq.Insts.Moulin_coreFieldScalar e
            self.l 2#usize messages s4
        let s6 ← moulin_majority.channel.Channel.impl.fields e.ch
        let f ← Slice.index_usize s6 0#usize
        let s7 := alloc.vec.Vec.deref f.entry
        let v ←
          packed.desk.told moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s7
            3#usize messages
        let v1 ← packed.desk.Desk.mixed self e.ch.group v
        massert (0#usize < 2#usize)
        let (v2, index_mut_back) ← Array.index_mut_usize self.covers 0#usize
        let a := index_mut_back v2
        let a1 ← Array.update a 0#usize v1
        let given3 := deref_mut_back2 s5
        ok (some (alloc.vec.Vec.new Std.U8, given3),
          { self with covers := a1 })
      else
        if n = 4#usize
        then
          let i1 := Slice.len messages
          let rows :=
            alloc.vec.Vec.with_capacity (alloc.vec.Vec moulin_core.field.Fp) i1
          let i2 := Slice.len messages
          let rows1 ←
            packed.desk.Desk.give_loop { start := 0#usize, «end» := i2 }
              messages rows
          let v ← packed.desk.Desk.mixed self e.ch.group rows1
          massert (1#usize < 2#usize)
          let (v1, index_mut_back) ← Array.index_mut_usize self.covers 1#usize
          let a := index_mut_back v1
          let a1 ← Array.update a 1#usize v
          let values ←
            packed.desk.Desk.read { self with covers := a1 } e n messages
          if n = 3#usize
          then
            let o ← packed.desk.roots values
            let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let s := alloc.vec.Vec.deref val
              let v2 ←
                moulin_core.pack.write_values
                  moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
              ok (some (v2, given), { self with covers := a1 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let o1 ←
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec
                  Std.U8))) residual
              ok (o1, { self with covers := a1 })
          else
            if n = packed.layout.RESULTS
            then
              let s := alloc.vec.Vec.deref values
              let v2 ←
                moulin_core.pack.write_values
                  moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
              ok (some (v2, given), { self with covers := a1 })
            else
              let (l, l1, lead) ←
                if n = packed.layout.NONCES
                then
                  do
                  let lead1 ← self.l.k * self.l.b
                  ok (self.l, self.l, lead1)
                else ok (self.l, self.l, 0#usize)
              let s ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice
                  moulin_core.field.Fp) values { start := lead }
              let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut given)
              let s2 ← packed.desk.share e.ch.group l1 0#usize l1.k s s1
              let s3 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice
                  moulin_core.field.Fp) values { «end» := lead }
              let v2 ←
                moulin_core.pack.write_values
                  moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s3
              let given1 := deref_mut_back s2
              ok (some (v2, given1), { l, covers := a1 })
        else
          let values ← packed.desk.Desk.read self e n messages
          if n = 3#usize
          then
            let o ← packed.desk.roots values
            let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let s := alloc.vec.Vec.deref val
              let v ←
                moulin_core.pack.write_values
                  moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
              ok (some (v, given), self)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let o1 ←
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec
                  Std.U8))) residual
              ok (o1, self)
          else
            if n = packed.layout.RESULTS
            then
              let s := alloc.vec.Vec.deref values
              let v ←
                moulin_core.pack.write_values
                  moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
              ok (some (v, given), self)
            else
              let (l, l1, lead) ←
                if n = packed.layout.NONCES
                then
                  do
                  let lead1 ← self.l.k * self.l.b
                  ok (self.l, self.l, lead1)
                else ok (self.l, self.l, 0#usize)
              let s ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice
                  moulin_core.field.Fp) values { start := lead }
              let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut given)
              let s2 ← packed.desk.share e.ch.group l1 0#usize l1.k s s1
              let s3 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice
                  moulin_core.field.Fp) values { «end» := lead }
              let v ←
                moulin_core.pack.write_values
                  moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s3
              let given1 := deref_mut_back s2
              ok (some (v, given1), { self with l })

end moulin_lines
