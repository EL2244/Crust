-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.Layout
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::zeroed]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.zeroed
  (self : packed.layout.Layout) (n : Std.Usize) : Result Std.Usize := do
  match n.val with
  | 3 => ok self.roots
  | 4 => let i ← moulin_majority.coins.COIN_BITS * self.groups
         self.b + i
  | 5 =>
    let i ← 2#usize * self.lines
    let i1 ← Array.index_usize moulin_majority.coins.STEPS 0#usize
    let i2 ← i1 * self.groups
    i + i2
  | 6 =>
    let i ← Array.index_usize moulin_majority.coins.STEPS 1#usize
    let i1 ← i * self.groups
    self.lines + i1
  | 11 => 2#usize * self.groups
  | _ =>
    let i ← n - 5#usize
    let i1 ← Array.index_usize moulin_majority.coins.STEPS i
    i1 * self.groups

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::start]: loop body 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.layout.Layout.start_loop.body
  (self : packed.layout.Layout) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some e =>
    let i ← packed.layout.Layout.zeroed self e
    let sum1 ← sum + i
    ok (cont (iter1, sum1))

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::start]: loop 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.layout.Layout.start_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.layout.Layout)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => packed.layout.Layout.start_loop.body self iter1 sum1)
    (iter, sum)

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::start]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[reducible]
def _root_.moulin_lines.packed.layout.Layout.start
  (self : packed.layout.Layout) (n : Std.Usize) : Result Std.Usize := do
  packed.layout.Layout.start_loop { start := 3#usize, «end» := n } self 0#usize

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::pair_at]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.pair_at
  (self : packed.layout.Layout) (c : Std.Usize) : Result Std.Usize := do
  let i ← self.k * self.tied
  let i1 ← self.each * c
  let i2 ← i + i1
  self.width * i2

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::rest]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.rest
  (self : packed.layout.Layout) : Result Std.Usize := do
  packed.layout.Layout.pair_at self self.candidates

/-- [moulin_lines::packed::layout::RESULTS]
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.packed.layout.RESULTS : Std.Usize := 11#usize

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::of]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.of
  (task : moulin_majority.committee.Task) (profile1 : profile.Profile) :
  Result packed.layout.Layout
  := do
  let i := alloc.vec.Vec.len task.group.old
  let width ← i - task.group.f
  let lines ← layout.Profile.lines profile1
  let b ← moulin_core.dist.COORDINATES * profile1.attempts
  let candidates ← moulin_majority.rounding.candidates task
  let i1 ← layout.Profile.signs profile1
  let i2 ← moulin_majority.coins.COIN_BITS * profile1.attempts
  let roots ← i1 + i2
  let i3 ← moulin_majority.coins.TIED
  let i4 ← 2#usize * i3
  let i5 ← i4 * profile1.attempts
  let tied ← moulin_majority.deal.per i5 width
  let each ← moulin_majority.deal.per moulin_core.dist.COORDINATES width
  let i6 ← Array.index_usize moulin_majority.coins.STEPS 0#usize
  let i7 ← Array.index_usize moulin_majority.coins.STEPS 1#usize
  let i8 ← i6 + i7
  let i9 ← Array.index_usize moulin_majority.coins.STEPS 2#usize
  let i10 ← i8 + i9
  let i11 ← Array.index_usize moulin_majority.coins.STEPS 3#usize
  let i12 ← i10 + i11
  let i13 ← Array.index_usize moulin_majority.coins.STEPS 4#usize
  let i14 ← i12 + i13
  let i15 ← Array.index_usize moulin_majority.coins.STEPS 5#usize
  let steps ← i14 + i15
  let i16 ← 2#usize * b
  let i17 ← roots + i16
  let i18 ← i17 + lines
  let i19 ← moulin_majority.coins.COIN_BITS + steps
  let i20 ← i19 * profile1.attempts
  let i21 ← i18 + i20
  let i22 ← i21 + task.group.k
  let first ← i22 + 1#usize
  let i23 ← task.group.k * b
  let i24 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize first i23
  let pieces ← moulin_majority.fold.pieces i24
  let i25 ← task.group.f + task.group.k
  let d ← i25 - 1#usize
  let a := Array.repeat 3#usize 0#usize
  let i26 ← Array.index_usize pieces 0#usize
  let i27 ← 2#usize * i26
  let i28 ← 4#usize + i27
  let i29 ← Array.index_usize pieces 1#usize
  let i30 ← 2#usize * i29
  let i31 ← i28 + i30
  let check ← moulin_majority.suite.D * i31
  let i32 ←
    packed.layout.Layout.rest
      {
        k := task.group.k,
        d,
        groups := profile1.attempts,
        lines,
        b,
        width,
        roots,
        tied,
        each,
        candidates,
        pieces,
        counts := a
      }
  let i33 ← i32 + moulin_core.dist.COORDINATES
  let i34 ← moulin_core.ntt.N * task.group.k
  let i35 ← i34 * profile1.attempts
  let i36 ← i33 + i35
  let i37 ← i36 + check
  let i38 ← Array.index_usize task.extra 0#usize
  let i39 ← i37 + i38
  let kept ← i39 + moulin_majority.suite.D
  let i40 ←
    packed.layout.Layout.start
      {
        k := task.group.k,
        d,
        groups := profile1.attempts,
        lines,
        b,
        width,
        roots,
        tied,
        each,
        candidates,
        pieces,
        counts := a
      } packed.layout.RESULTS
  let i41 ← 3#usize * moulin_majority.suite.D
  let i42 ← i40 + i41
  let i43 ← moulin_core.dist.COORDINATES * candidates
  let i44 ← Array.index_usize task.extra 1#usize
  let i45 ← i43 + i44
  let i46 ← 2#usize * moulin_majority.suite.DQ
  let i47 ← i45 + i46
  ok
    {
      k := task.group.k,
      d,
      groups := profile1.attempts,
      lines,
      b,
      width,
      roots,
      tied,
      each,
      candidates,
      pieces,
      counts := (Array.make 3#usize [ i42, kept, i47 ])
    }

/-- [moulin_lines::packed::layout::NONCES]
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.packed.layout.NONCES : Std.Usize := 7#usize

/-- [moulin_lines::packed::layout::weights_at]: loop body 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.layout.weights_at_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (x : F) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec F) (product : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    F) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some a =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) row a
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t product
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) row a
    let t2 ← Slice.index_usize nodes a
    let t3 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub x t2
    let product1 ←
      moulin_corefieldScalarInst.coreopsarithMulInst.mul product t3
    let row1 := index_mut_back t1
    ok (cont (iter1, row1, product1))

/-- [moulin_lines::packed::layout::weights_at]: loop 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.layout.weights_at_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F) (x : F)
  (row : alloc.vec.Vec F) (product : F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1, product1) => packed.layout.weights_at_loop0.body
      moulin_corefieldScalarInst nodes x iter1 row1 product1)
    (iter, row, product)

/-- [moulin_lines::packed::layout::weights_at]: loop body 1:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.layout.weights_at_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (x : F) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec F) (product : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    F) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some back =>
    let i := Slice.len nodes
    let i1 ← i - 1#usize
    let a ← i1 - back
    let i2 := alloc.vec.Vec.len row
    let row1 ←
      if a < i2
      then
        do
        let t ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) row a
        let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t product
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) row
            a
        ok (index_mut_back t1)
      else ok row
    let t ← Slice.index_usize nodes a
    let t1 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub x t
    let product1 ←
      moulin_corefieldScalarInst.coreopsarithMulInst.mul product t1
    ok (cont (iter1, row1, product1))

/-- [moulin_lines::packed::layout::weights_at]: loop 1:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.layout.weights_at_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F) (x : F)
  (row : alloc.vec.Vec F) (product : F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1, product1) => packed.layout.weights_at_loop1.body
      moulin_corefieldScalarInst nodes x iter1 row1 product1)
    (iter, row, product)

/-- [moulin_lines::packed::layout::weights_at]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.weights_at
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (below : Slice F) (x : F) :
  Result (alloc.vec.Vec F)
  := do
  let row ←
    alloc.slice.Slice.to_vec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst below
  let product ← moulin_corefieldScalarInst.ONE
  let i := alloc.vec.Vec.len row
  let row1 ←
    packed.layout.weights_at_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := i } nodes x row product
  let product1 ← moulin_corefieldScalarInst.ONE
  let i1 := Slice.len nodes
  packed.layout.weights_at_loop1 moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } nodes x row1 product1

/-- [moulin_lines::packed::layout::weights]: loop body 1:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.layout.weights_loop0_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (a : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (below : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some b =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) below a
    let t1 ←
      if a = b
      then moulin_corefieldScalarInst.ONE
      else
        do
        let t2 ← Slice.index_usize nodes a
        let t3 ← Slice.index_usize nodes b
        moulin_corefieldScalarInst.coreopsarithSubInst.sub t2 t3
    let t2 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t t1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) below a
    let below1 := index_mut_back t2
    ok (cont (iter1, below1))

/-- [moulin_lines::packed::layout::weights]: loop 1:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.layout.weights_loop0_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F)
  (below : alloc.vec.Vec F) (a : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, below1) => packed.layout.weights_loop0_loop0.body
      moulin_corefieldScalarInst nodes a iter1 below1)
    (iter, below)

/-- [moulin_lines::packed::layout::weights]: loop body 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.layout.weights_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (iter : core.ops.range.Range Std.Usize)
  (below : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some a =>
    let i := Slice.len nodes
    let below1 ←
      packed.layout.weights_loop0_loop0 moulin_corefieldScalarInst
        { start := 0#usize, «end» := i } nodes below a
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) below1 a
    let t1 ← moulin_corefieldScalarInst.inv t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) below1
        a
    let below2 := index_mut_back t1
    ok (cont (iter1, below2))

/-- [moulin_lines::packed::layout::weights]: loop 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.layout.weights_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F)
  (below : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, below1) => packed.layout.weights_loop0.body
      moulin_corefieldScalarInst nodes iter1 below1)
    (iter, below)

/-- [moulin_lines::packed::layout::weights]: loop body 2:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.layout.weights_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (targets : Slice F) (below : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let s := alloc.vec.Vec.deref below
    let t1 ← Slice.index_usize targets t
    let v ← packed.layout.weights_at moulin_corefieldScalarInst nodes s t1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [moulin_lines::packed::layout::weights]: loop 2:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.layout.weights_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F) (targets : Slice F)
  (below : alloc.vec.Vec F) (out : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => packed.layout.weights_loop1.body
      moulin_corefieldScalarInst nodes targets below iter1 out1)
    (iter, out)

/-- [moulin_lines::packed::layout::weights]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.weights
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (count : Std.Usize) (targets : Slice F) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  let t ← moulin_corefieldScalarInst.ONE
  let below ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t count
  let i := Slice.len targets
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i
  let below1 ←
    packed.layout.weights_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := count } nodes below
  let i1 := Slice.len targets
  packed.layout.weights_loop1 moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } nodes targets below1 out

/-- [moulin_lines::packed::layout::slots]: loop body 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.layout.slots_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    if s = 0#usize
    then
      let t ← moulin_corefieldScalarInst.small 0#i64
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))
    else
      let i ← lift (UScalar.hcast .I64 s)
      let i1 ← 128#i64 + i
      let t ← moulin_corefieldScalarInst.small i1
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))

/-- [moulin_lines::packed::layout::slots]: loop 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.layout.slots_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.layout.slots_loop.body
      moulin_corefieldScalarInst iter1 out1)
    (iter, out)

/-- [moulin_lines::packed::layout::slots]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.slots
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (first : Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let out := alloc.vec.Vec.with_capacity F k
  packed.layout.slots_loop moulin_corefieldScalarInst
    { start := first, «end» := k } out

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::ahead]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.ahead
  (self : packed.layout.Layout) (n : Std.Usize) : Result Std.Usize := do
  if n = packed.layout.NONCES
  then ok self.b
  else ok 0#usize

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::cover_of]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.cover_of
  (self : packed.layout.Layout) (n : Std.Usize) (start : Std.Usize)
  (j : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  let i ← packed.layout.Layout.ahead self n
  if j < i
  then
    let i1 ← self.width * self.each
    let i2 ← j / moulin_core.dist.COORDINATES
    let i3 ← i1 * i2
    let i4 ← j % moulin_core.dist.COORDINATES
    let i5 ← i3 + i4
    ok (Array.make 2#usize [ 1#usize, i5 ])
  else
    if n = packed.layout.RESULTS
    then
      let i1 ← 2#usize * self.groups
      if i1 <= j
      then
        let i2 ← 2#usize * self.groups
        let i3 ← j - i2
        ok (Array.make 2#usize [ 0#usize, i3 ])
      else
        let i2 ← self.width * self.tied
        let i3 ← i2 + start
        let i4 ← i3 + j
        let i5 ← packed.layout.Layout.ahead self n
        let i6 ← i4 - i5
        ok (Array.make 2#usize [ 0#usize, i6 ])
    else
      let i1 ← self.width * self.tied
      let i2 ← i1 + start
      let i3 ← i2 + j
      let i4 ← packed.layout.Layout.ahead self n
      let i5 ← i3 - i4
      ok (Array.make 2#usize [ 0#usize, i5 ])

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::shown]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.shown
  (self : packed.layout.Layout) (n : Std.Usize) : Result Std.Usize := do
  let i ← packed.layout.Layout.ahead self n
  let i1 ← packed.layout.Layout.zeroed self n
  let i2 ← i + i1
  let i3 ←
    if n = packed.layout.RESULTS
    then
      do
      let i4 ← moulin_majority.coins.TIED
      let i5 ← 2#usize * i4
      i5 * self.groups
    else ok 0#usize
  i2 + i3

/-- [moulin_lines::packed::layout::rank]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.rank
  («at» : Std.Usize) (g : Std.Usize) (m : Std.Usize) : Result Std.Usize := do
  let i ← «at» + m
  let i1 ← g % m
  let i2 ← i - i1
  i2 % m

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::side]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.side
  (self : packed.layout.Layout) (group : moulin_majority.group.Group)
  (v : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  let (side, degree) ←
    if v = 0#usize
    then do
         let v1 ← moulin_majority.group.Group.olds group
         ok (v1, self.d)
    else
      do
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize group.holders
      ok (v1, group.f)
  let i := alloc.vec.Vec.len side
  let i1 ← i - degree
  let «open» ← i1 - 1#usize
  ok (side, «open»)

/-- [moulin_lines::packed::layout::tells]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.tells
  (i : Std.Usize) (j : Std.Usize) (g : Std.Usize) (m : Std.Usize)
  («open» : Std.Usize) :
  Result Bool
  := do
  let dropped : Bool ←
    if i < m
    then
      do
      let i1 ← packed.layout.rank i g m
      if i1 >= «open»
      then let i2 ← packed.layout.rank j g m
           ok (i2 = 0#usize)
      else ok false
    else ok false
  let i1 ← packed.layout.rank j g m
  if i1 < «open»
  then if i != j
       then ok (¬ dropped)
       else ok false
  else ok false

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::gives]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.gives
  (self : packed.layout.Layout) (n : Std.Usize) (v : Std.Usize) :
  Result Std.Usize
  := do
  if n = 2#usize
  then Array.index_usize self.counts v
  else
    if v = 0#usize
    then
      if n >= 4#usize
      then
        if n < packed.layout.RESULTS
        then packed.layout.Layout.zeroed self n
        else ok 0#usize
      else ok 0#usize
    else ok 0#usize

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::got]: loop body 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.packed.layout.Layout.got_loop.body
  (n : Std.Usize) (side : alloc.vec.Vec Std.Usize) («open» : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : packed.layout.Layout) (group : moulin_majority.group.Group)
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.layout.Layout
    × moulin_majority.group.Group × (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some g =>
    let (self1, group1, b) ←
      if n = 2#usize
      then
        do
        let i ← g / self.width
        let i1 := alloc.vec.Vec.len side
        let i2 ← packed.layout.rank «at» i i1
        ok (self, group, decide (i2 < «open»))
      else
        do
        let i := alloc.vec.Vec.len side
        let i1 ← packed.layout.rank «at» g i
        ok (self, group, decide (i1 >= group.f))
    if b
    then
      let places1 ← alloc.vec.Vec.push places g
      ok (cont (iter1, self1, group1, places1))
    else ok (cont (iter1, self1, group1, places))

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::got]: loop 0:
    Source: 'moulin/lines/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.packed.layout.Layout.got_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.layout.Layout)
  (group : moulin_majority.group.Group) (n : Std.Usize)
  (side : alloc.vec.Vec Std.Usize) («open» : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, self1, group1, places1) => packed.layout.Layout.got_loop.body
      n side «open» «at» iter1 self1 group1 places1)
    (iter, self, group, places)

/-- [moulin_lines::packed::layout::{moulin_lines::packed::layout::Layout}::got]:
    Source: 'moulin/lines/src/packed/layout.rs' -/
def _root_.moulin_lines.packed.layout.Layout.got
  (self : packed.layout.Layout) (group : moulin_majority.group.Group)
  (n : Std.Usize) (v : Std.Usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let (side, «open») ← packed.layout.Layout.side self group v
  let s := alloc.vec.Vec.deref side
  let «at» ← moulin_majority.group.position s j
  let i := alloc.vec.Vec.len side
  let i1 ← if «at» < i
           then packed.layout.Layout.gives self n v
           else ok 0#usize
  packed.layout.Layout.got_loop { start := 0#usize, «end» := i1 } self group n
    side «open» (alloc.vec.Vec.new Std.Usize) «at»

end moulin_lines
