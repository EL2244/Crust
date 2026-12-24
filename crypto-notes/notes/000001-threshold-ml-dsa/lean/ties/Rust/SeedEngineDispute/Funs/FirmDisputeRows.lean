-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::rows::parts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.parts_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (firm.dispute.sums.Value T)) (base : firm.dispute.field.Base)
  (slot : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (firm.dispute.sums.Value T))) (alloc.vec.Vec (firm.dispute.sums.Value T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← 2#usize * t
    let a ← Slice.index_usize claims i
    let i1 ← 2#usize * t
    let i2 ← i1 + 1#usize
    let b ← Slice.index_usize claims i2
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) out slot
    let a1 ← firm.dispute.field.Base.mul base a.small b.small
    let a2 ← firm.dispute.field.Base.add base v.small a1
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) out slot
    let out1 := index_mut_back { v1 with small := a2 }
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) out1 slot
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.times a.whole b.whole
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.plus v2.whole t1
    let (v3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) out1 slot
    let out2 := index_mut_back1 { v3 with whole := t2 }
    ok (cont (iter1, out2))

/-- [seed_engine::firm::dispute::rows::parts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.parts_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (claims : Slice (firm.dispute.sums.Value T)) (base : firm.dispute.field.Base)
  (slot : Std.Usize) (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.parts_loop0.body fieldWholeInst
      claims base slot iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::parts]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.parts_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (i : Std.Usize)
  (v : alloc.vec.Vec (Bool × Std.Usize))
  (claims : Slice (firm.dispute.sums.Value T)) (base : firm.dispute.field.Base)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (firm.dispute.sums.Value T))) (alloc.vec.Vec (firm.dispute.sums.Value T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool ×
        Std.Usize)) v k1
    let i1 ← 2#usize * i
    let i2 ← i1 + k1
    let x ← Slice.index_usize claims i2
    let (less, s) := p
    let x1 ←
      if less
      then ok x
      else
        do
        let v1 ←
          firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
            fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
        firm.dispute.sums.Value.minus fieldWholeInst v1 base x
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) out s
    let v2 ← firm.dispute.sums.Value.minus fieldWholeInst v1 base x1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) out s
    let out1 := index_mut_back v2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::rows::parts]: loop 1:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.parts_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Bool × Std.Usize))
  (claims : Slice (firm.dispute.sums.Value T)) (base : firm.dispute.field.Base)
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.parts_loop1.body fieldWholeInst i v
      claims base iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::parts]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.parts
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (terms1 : keys.Terms) (line : program.Line) (r : firm.dispute.rows.Reads)
  (claims : Slice (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  let r1 ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of terms1 r1
  let slot ← lift (core.option.Option.unwrap_or line.slot 0#usize)
  let v ←
    firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
      fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
  let out ←
    alloc.vec.from_elem (firm.dispute.sums.Value.Insts.CoreCloneClone
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst) v
      terms1.slots
  let out1 ←
    firm.dispute.rows.parts_loop0 fieldWholeInst
      { start := 0#usize, «end» := r.pairs } claims base slot out
  let i := alloc.vec.Vec.len r.linear
  firm.dispute.rows.parts_loop1 fieldWholeInst { start := 0#usize, «end» := i }
    r.pairs r.linear claims base out1

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Reads}::across]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.Reads.across_loop.body
  (w : program.Wire) (lane : Std.Usize) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.rows.Reads) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.rows.Reads) firm.dispute.rows.Reads)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some s =>
    let i ← lane + s
    let v ← alloc.vec.Vec.push self.lanes (w, i)
    let i1 ← slot + s
    let v1 ← alloc.vec.Vec.push self.linear (false, i1)
    ok (cont (iter1, { self with lanes := v, linear := v1 }))

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Reads}::across]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.Reads.across_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.rows.Reads)
  (w : program.Wire) (lane : Std.Usize) (slot : Std.Usize) :
  Result firm.dispute.rows.Reads
  := do
  loop
    (fun (iter1, self1) => firm.dispute.rows.Reads.across_loop.body w lane slot
      iter1 self1)
    (iter, self)

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Reads}::across]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.rows.Reads.across
  (self : firm.dispute.rows.Reads) (w : program.Wire) (lane : Std.Usize)
  (slot : Std.Usize) (count : Std.Usize) :
  Result firm.dispute.rows.Reads
  := do
  firm.dispute.rows.Reads.across_loop { start := 0#usize, «end» := count } self
    w lane slot

/-- [seed_engine::firm::dispute::rows::dot_reads]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.dot_reads_loop.body
  (w : program.Wire) (i : Std.Isize) (i1 : Std.Isize) (i2 : Std.Isize)
  (w1 : program.Wire) (i3 : Std.Isize) (i4 : Std.Isize) (i5 : Std.Isize)
  (i6 : Std.Usize) (i7 : Std.Usize) (entry : Std.Usize) (o : Std.Usize)
  (sizes : Array Std.Usize 2#usize) (iter : core.ops.range.Range Std.Usize)
  (lanes1 : alloc.vec.Vec (program.Wire × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wire × Std.Usize))) (alloc.vec.Vec (program.Wire × Std.Usize)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done lanes1)
  | some b =>
    let i8 ← entry / i7
    let i9 ← Array.index_usize sizes 0#usize
    let o2 ←
      program.View.entry { wire := w, start := i, row := i1, step := i2 } i8 b
        i9
    let i10 ← entry % i7
    let i11 ← Array.index_usize sizes 1#usize
    let o3 ←
      program.View.entry { wire := w1, start := i3, row := i4, step := i5 } i10
        b i11
    match o2 with
    | none => ok (cont (iter1, lanes1))
    | some x =>
      match o3 with
      | none => ok (cont (iter1, lanes1))
      | some y =>
        let i12 ← x * i6
        let i13 ← i12 + o
        let lanes2 ← alloc.vec.Vec.push lanes1 (w, i13)
        let i14 ← y * i6
        let i15 ← i14 + o
        let lanes3 ← alloc.vec.Vec.push lanes2 (w1, i15)
        ok (cont (iter1, lanes3))

/-- [seed_engine::firm::dispute::rows::dot_reads]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.dot_reads_loop
  (iter : core.ops.range.Range Std.Usize) (w : program.Wire) (i : Std.Isize)
  (i1 : Std.Isize) (i2 : Std.Isize) (w1 : program.Wire) (i3 : Std.Isize)
  (i4 : Std.Isize) (i5 : Std.Isize) (i6 : Std.Usize) (i7 : Std.Usize)
  (lanes1 : alloc.vec.Vec (program.Wire × Std.Usize)) (entry : Std.Usize)
  (o : Std.Usize) (sizes : Array Std.Usize 2#usize) :
  Result (alloc.vec.Vec (program.Wire × Std.Usize))
  := do
  loop
    (fun (iter1, lanes2) => firm.dispute.rows.dot_reads_loop.body w i i1 i2 w1
      i3 i4 i5 i6 i7 entry o sizes iter1 lanes2)
    (iter, lanes1)

/-- [seed_engine::firm::dispute::rows::dot_reads]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.dot_reads
  (plan : program.Plan) (d : program.Dot) (lane : Std.Usize)
  (lanes1 : alloc.vec.Vec (program.Wire × Std.Usize)) :
  Result (alloc.vec.Vec (program.Wire × Std.Usize))
  := do
  let entry ← lane / d.outer
  let o ← lane % d.outer
  let i ← program.Plan.count plan d.left.wire
  let i1 ← i / d.outer
  let i2 ← program.Plan.count plan d.right.wire
  let i3 ← i2 / d.outer
  firm.dispute.rows.dot_reads_loop { start := 0#usize, «end» := d.inner }
    d.left.wire d.left.start d.left.row d.left.step d.right.wire d.right.start
    d.right.row d.right.step d.outer d.cols lanes1 entry o
    (Array.make 2#usize [ i1, i3 ])

/-- [seed_engine::firm::dispute::rows::reads]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.reads_loop0.body
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lanes1 : alloc.vec.Vec (program.Wire × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wire × Std.Usize))) (alloc.vec.Vec (program.Wire × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes1)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let lanes2 ← alloc.vec.Vec.push lanes1 (w, lane)
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let lanes3 ← alloc.vec.Vec.push lanes2 (w1, lane)
    ok (cont (iter1, lanes3))

/-- [seed_engine::firm::dispute::rows::reads]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.reads_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (lane : Std.Usize)
  (lanes1 : alloc.vec.Vec (program.Wire × Std.Usize)) :
  Result (alloc.vec.Vec (program.Wire × Std.Usize))
  := do
  loop
    (fun (iter1, lanes2) => firm.dispute.rows.reads_loop0.body v lane iter1
      lanes2)
    (iter, lanes1)

/-- [seed_engine::firm::dispute::rows::reads]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.reads_loop1.body
  (plan : program.Plan) (v : alloc.vec.Vec program.Wire) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.rows.Reads) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.rows.Reads) firm.dispute.rows.Reads)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let v1 ← alloc.vec.Vec.push out.lanes (w, lane)
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w1
    let v2 ← alloc.vec.Vec.push out.linear (false, n.slot)
    ok (cont (iter1, { out with lanes := v1, linear := v2 }))

/-- [seed_engine::firm::dispute::rows::reads]: loop 1:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.reads_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec program.Wire) (lane : Std.Usize)
  (out : firm.dispute.rows.Reads) :
  Result firm.dispute.rows.Reads
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.reads_loop1.body plan v lane iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::reads]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.reads
  (plan : program.Plan) (line : program.Line) (lane : Std.Usize) :
  Result firm.dispute.rows.Reads
  := do
  let slot ← lift (core.option.Option.unwrap_or line.slot 0#usize)
  let i := alloc.vec.Vec.len line.form.products
  let lanes1 ←
    firm.dispute.rows.reads_loop0 { start := 0#usize, «end» := i }
      line.form.products lane (alloc.vec.Vec.new (program.Wire × Std.Usize))
  let lanes2 ←
    match line.dot with
    | none => ok lanes1
    | some d => firm.dispute.rows.dot_reads plan d lane lanes1
  let i1 := alloc.vec.Vec.len lanes2
  let i2 ← i1 / 2#usize
  let out ←
    match line.form.linear with
    | none =>
      ok
        ({
           lanes := lanes2,
           pairs := i2,
           linear := (alloc.vec.Vec.new (Bool × Std.Usize))
         } : firm.dispute.rows.Reads)
    | some w =>
      let b := core.option.Option.is_none line.slot
      if b
      then
        do
        let i3 ← program.Plan.count plan w
        firm.dispute.rows.Reads.across
          {
            lanes := lanes2,
            pairs := i2,
            linear := (alloc.vec.Vec.new (Bool × Std.Usize))
          } w lane slot i3
      else
        firm.dispute.rows.Reads.across
          {
            lanes := lanes2,
            pairs := i2,
            linear := (alloc.vec.Vec.new (Bool × Std.Usize))
          } w lane slot 1#usize
  let i3 := alloc.vec.Vec.len line.parts
  let out1 ←
    firm.dispute.rows.reads_loop1 { start := 0#usize, «end» := i3 } plan
      line.parts lane out
  match line.wire with
  | none => ok out1
  | some w =>
    let v ← alloc.vec.Vec.push out1.lanes (w, lane)
    let v1 ← alloc.vec.Vec.push out1.linear (true, slot)
    ok { out1 with lanes := v, linear := v1 }

/-- [seed_engine::firm::dispute::rows::add_row]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.add_row_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (s : store.Store)
  (v : alloc.vec.Vec (program.Wire × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (claims : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (firm.dispute.sums.Value T))) (alloc.vec.Vec (firm.dispute.sums.Value T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done claims)
  | some k1 =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize)) v k1
    let d ← store.Store.point s w
    let s1 ← fieldWholeInst.checkBigInst.WholeInst.of d
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize)) v k1
    let t ← Slice.index_usize s1 i
    let v1 ← firm.dispute.sums.Value.impl.whole fieldWholeInst t
    let claims1 ← alloc.vec.Vec.push claims v1
    ok (cont (iter1, claims1))

/-- [seed_engine::firm::dispute::rows::add_row]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.add_row_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (s : store.Store)
  (v : alloc.vec.Vec (program.Wire × Std.Usize))
  (claims : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  loop
    (fun (iter1, claims1) => firm.dispute.rows.add_row_loop0.body
      fieldWholeInst s v iter1 claims1)
    (iter, claims)

/-- [seed_engine::firm::dispute::rows::add_row]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.add_row_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (w : T)
  (row : alloc.vec.Vec (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (sums : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some s =>
    let t ← Slice.index_usize sums s
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) row s
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.times w v.whole
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.plus t t1
    let s1 ← Slice.update sums s t2
    ok (cont (iter1, s1))

/-- [seed_engine::firm::dispute::rows::add_row]: loop 1:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.add_row_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (w : T) (sums : Slice T)
  (row : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, sums1) => firm.dispute.rows.add_row_loop1.body fieldWholeInst
      w row iter1 sums1)
    (iter, sums)

/-- [seed_engine::firm::dispute::rows::add_row]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.add_row
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (line : program.Line) (lane : Std.Usize) 
  (w : T) (sums : Slice T) :
  Result (Slice T)
  := do
  let r ← firm.dispute.rows.reads v.plan line lane
  let slot ← lift (core.option.Option.unwrap_or line.slot 0#usize)
  let i := alloc.vec.Vec.len r.lanes
  let claims ←
    firm.dispute.rows.add_row_loop0 fieldWholeInst
      { start := 0#usize, «end» := i } v.store r.lanes (alloc.vec.Vec.new
      (firm.dispute.sums.Value T))
  let s := alloc.vec.Vec.deref claims
  let row ← firm.dispute.rows.parts fieldWholeInst v.plan.terms line r s
  let row1 ←
    match line.public with
    | none => ok row
    | some p =>
      do
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (firm.dispute.sums.Value T)) row slot
      let d ← store.Store.public v.store p
      let s1 ← fieldWholeInst.checkBigInst.WholeInst.of d
      let t ← Slice.index_usize s1 lane
      let t1 ← fieldWholeInst.checkBigInst.WholeInst.minus v1.whole t
      let (v2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (firm.dispute.sums.Value T)) row slot
      ok (index_mut_back { v2 with whole := t1 })
  let i1 := Slice.len sums
  firm.dispute.rows.add_row_loop1 fieldWholeInst
    { start := 0#usize, «end» := i1 } w sums row1

/-- [seed_engine::firm::dispute::rows::add_rows]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.add_rows_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (line : program.Line)
  (w : Slice T) (iter : core.ops.range.Range Std.Usize) (sums : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some lane =>
    let t ← Slice.index_usize w lane
    let sums1 ←
      firm.dispute.rows.add_row fieldWholeInst
        { plan := p, store := s, rid := a, views := s1, without := i } line
        lane t sums
    ok (cont (iter1, sums1))

/-- [seed_engine::firm::dispute::rows::add_rows]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.add_rows_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (line : program.Line) (w : Slice T) (sums : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, sums1) => firm.dispute.rows.add_rows_loop.body fieldWholeInst
      p s a s1 i line w iter1 sums1)
    (iter, sums)

/-- [seed_engine::firm::dispute::rows::add_rows]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.add_rows
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (line : program.Line) (w : Slice T)
  (p : (Std.Usize × Std.Usize)) (sums : Slice T) :
  Result (Slice T)
  := do
  let («from», «to») := p
  firm.dispute.rows.add_rows_loop fieldWholeInst
    { start := «from», «end» := «to» } v.plan v.store v.rid v.views v.without
    line w sums

/-- [seed_engine::firm::dispute::rows::grouped]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.grouped_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (data : store.Data) (count : Std.Usize)
  (w : Slice T) («to» : Std.Usize) (out : T) («at» : Std.Usize) :
  Result (ControlFlow (T × Std.Usize) T)
  := do
  if «at» < «to»
  then
    let i ← fieldWholeInst.checkBigInst.PACK
    let i1 ← «at» / i
    let i2 ← i1 + 1#usize
    let i3 ← fieldWholeInst.checkBigInst.PACK
    let next ← i2 * i3
    let «end» ← if next < «to»
                then ok next
                else ok «to»
    let i4 ← fieldWholeInst.checkBigInst.PACK
    let i5 ← «at» / i4
    let t ← Slice.index_usize w i5
    let t1 ← fieldWholeInst.group base data count «at» «end»
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.times t t1
    let out1 ← fieldWholeInst.checkBigInst.WholeInst.plus out t2
    ok (cont (out1, «end»))
  else ok (done out)

/-- [seed_engine::firm::dispute::rows::grouped]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.grouped_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (data : store.Data) (count : Std.Usize)
  (w : Slice T) («to» : Std.Usize) (out : T) («at» : Std.Usize) :
  Result T
  := do
  loop
    (fun (out1, at1) => firm.dispute.rows.grouped_loop.body fieldWholeInst base
      data count w «to» out1 at1)
    (out, «at»)

/-- [seed_engine::firm::dispute::rows::grouped]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.grouped
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (data : store.Data) (count : Std.Usize)
  (w : Slice T) («from» : Std.Usize) («to» : Std.Usize) :
  Result T
  := do
  let out ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  firm.dispute.rows.grouped_loop fieldWholeInst base data count w «to» out
    «from»

/-- [seed_engine::firm::dispute::rows::part]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.part
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (line : program.Line) (part : program.Wire)
  (w : Slice T) (p : (Std.Usize × Std.Usize)) :
  Result T
  := do
  let («from», «to») := p
  if «from» = 0#usize
  then
    if «to» = line.count
    then
      let f ← program.Form.impl.linear part
      let plain ←
        program.Line.plain (line.ring, line.count) f (none, none) none 0#u64
      fieldWholeInst.checkBigInst.rows v.plan v.store plain w false
    else
      let r ← fieldWholeInst.RING
      let b ← firm.dispute.field.Base.of v.plan.terms r
      let d ← store.Store.point v.store part
      firm.dispute.rows.grouped fieldWholeInst b d line.count w «from» «to»
  else
    let r ← fieldWholeInst.RING
    let b ← firm.dispute.field.Base.of v.plan.terms r
    let d ← store.Store.point v.store part
    firm.dispute.rows.grouped fieldWholeInst b d line.count w «from» «to»

/-- [seed_engine::firm::dispute::rows::add_parts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.add_parts_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (w : Slice T)
  (range : (Std.Usize × Std.Usize)) (line : program.Line)
  (parts : Slice program.Wire) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k1 =>
    let w1 ← Slice.index_usize parts k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        p.nodes w1
    let t ← Slice.index_usize sums n.slot
    let w2 ← Slice.index_usize parts k1
    let t1 ←
      firm.dispute.rows.part fieldWholeInst
        { plan := p, store := s, rid := a, views := s1, without := i } line w2
        w range
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.plus t t1
    let s2 ← Slice.update sums n.slot t2
    ok (cont (iter1, s2))

/-- [seed_engine::firm::dispute::rows::add_parts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.add_parts_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (w : Slice T) (range : (Std.Usize × Std.Usize))
  (sums : Slice T) (line : program.Line) (parts : Slice program.Wire) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, sums1) => firm.dispute.rows.add_parts_loop.body fieldWholeInst
      p s a s1 i w range line parts iter1 sums1)
    (iter, sums)

/-- [seed_engine::firm::dispute::rows::add_parts]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.add_parts
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (p : (program.Line × (Slice program.Wire)))
  (w : Slice T) (range : (Std.Usize × Std.Usize)) (sums : Slice T) :
  Result (Slice T)
  := do
  let (line, parts) := p
  let i := Slice.len parts
  firm.dispute.rows.add_parts_loop fieldWholeInst
    { start := 0#usize, «end» := i } v.plan v.store v.rid v.views v.without w
    range sums line parts

/-- [seed_engine::firm::dispute::rows::factor]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.factor
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (line : program.Line) (w : Slice T) (lane : Std.Usize) :
  Result T
  := do
  let b ← program.Ring.whole line.ring
  if b
  then Slice.index_usize w lane
  else
    match line.dot with
    | none =>
      let i ← fieldWholeInst.checkBigInst.PACK
      let i1 ← lane / i
      let t ← Slice.index_usize w i1
      let i2 ← fieldWholeInst.checkBigInst.PACK
      let i3 ← lane % i2
      let t1 ← fieldWholeInst.power i3
      fieldWholeInst.checkBigInst.WholeInst.times t t1
    | some d =>
      let entry ← lane / d.outer
      let o ← lane % d.outer
      let i ← fieldWholeInst.checkBigInst.PACK
      let (d1, _) ← program.Dot.checked d i
      let (r, c) ←
        if d1.cols != d.cols
        then do
             let i1 ← entry % d.cols
             let i2 ← entry / d.cols
             ok (i1, i2)
        else do
             let i1 ← entry / d.cols
             let i2 ← entry % d.cols
             ok (i1, i2)
      let i1 ← r * d.outer
      let i2 ← i1 + o
      let t ← Slice.index_usize w i2
      let t1 ← fieldWholeInst.power c
      fieldWholeInst.checkBigInst.WholeInst.times t t1

/-- [seed_engine::firm::dispute::rows::factors]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.factors_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (line : program.Line) (w : Slice T) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some lane =>
    let t ← firm.dispute.rows.factor fieldWholeInst line w lane
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::rows::factors]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.factors_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (line : program.Line) (w : Slice T)
  (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.factors_loop.body fieldWholeInst
      line w iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::factors]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.factors
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (line : program.Line) (w : Slice T) («from» : Std.Usize) («to» : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  let i ← «to» - «from»
  let out := alloc.vec.Vec.with_capacity T i
  firm.dispute.rows.factors_loop fieldWholeInst
    { start := «from», «end» := «to» } line w out

/-- [seed_engine::firm::dispute::rows::some_rows]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.some_rows
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (line : program.Line) (points : store.Data)
  (w : Slice T) (p : (Std.Usize × Std.Usize)) :
  Result T
  := do
  let («from», «to») := p
  let b := core.option.Option.is_none line.dot
  if b
  then
    firm.dispute.rows.grouped fieldWholeInst base points line.count w «from»
      «to»
  else
    let v ← firm.dispute.rows.factors fieldWholeInst line w «from» «to»
    let s := alloc.vec.Vec.deref v
    fieldWholeInst.lanes base points line.count «from» s

/-- [seed_engine::firm::dispute::rows::all_rows]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.all_rows
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (line : program.Line) (w : Slice T) :
  Result T
  := do
  let b := core.option.Option.is_none line.dot
  if b
  then fieldWholeInst.checkBigInst.rows v.plan v.store line w true
  else
    let (t, x, y) ←
      fieldWholeInst.checkBigInst.joined v.plan v.store line w
        (alloc.vec.Vec.new T) (alloc.vec.Vec.new T)
    let s := alloc.vec.Vec.deref x
    let s1 := alloc.vec.Vec.deref y
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.dot s s1
    fieldWholeInst.checkBigInst.WholeInst.plus t t1

/-- [seed_engine::firm::dispute::rows::sub_residues]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.sub_residues_loop.body
  (base : firm.dispute.field.Base) (x : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let a ← firm.dispute.field.pt i1
    let i2 ← Slice.index_usize x i
    let a1 ← firm.dispute.field.pt i2
    let a2 ← firm.dispute.field.Base.sub base a a1
    let i3 ← Array.index_usize a2 0#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    let s ← Slice.update out i i4
    ok (cont (iter1, s))

/-- [seed_engine::firm::dispute::rows::sub_residues]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.sub_residues_loop
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (out : Slice Std.U32) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.sub_residues_loop.body base x iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::sub_residues]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.sub_residues
  (base : firm.dispute.field.Base) (out : Slice Std.U32) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len x
  firm.dispute.rows.sub_residues_loop { start := 0#usize, «end» := i } base out
    x

/-- [seed_engine::firm::dispute::rows::add_residues]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.add_residues_loop.body
  (base : firm.dispute.field.Base) (x : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let a ← firm.dispute.field.pt i1
    let i2 ← Slice.index_usize x i
    let a1 ← firm.dispute.field.pt i2
    let a2 ← firm.dispute.field.Base.add base a a1
    let i3 ← Array.index_usize a2 0#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    let s ← Slice.update out i i4
    ok (cont (iter1, s))

/-- [seed_engine::firm::dispute::rows::add_residues]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.add_residues_loop
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (out : Slice Std.U32) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.add_residues_loop.body base x iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::add_residues]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.add_residues
  (base : firm.dispute.field.Base) (out : Slice Std.U32) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len x
  firm.dispute.rows.add_residues_loop { start := 0#usize, «end» := i } base out
    x

/-- [seed_engine::firm::dispute::rows::residue_points]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.residue_points
  (store1 : store.Store) (base : firm.dispute.field.Base) (line : program.Line)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  let d ← terms.evaluate store1 line.ring line.count line.form
  let s ← store.Data.residues d
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let out1 ←
    match line.dot with
    | none => ok out
    | some d1 =>
      do
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let v ← terms.dot.shorts store1 d1 none
      let s2 := alloc.vec.Vec.deref v
      let s3 ← firm.dispute.rows.add_residues base s1 s2
      ok (deref_mut_back s3)
  let out2 ←
    match line.wire with
    | none => ok out1
    | some w =>
      do
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
      let d1 ← store.Store.point store1 w
      let s2 ← store.Data.residues d1
      let s3 ← firm.dispute.rows.sub_residues base s1 s2
      ok (deref_mut_back s3)
  match line.public with
  | none => ok out2
  | some p =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out2)
    let d1 ← store.Store.public store1 p
    let s2 ← store.Data.residues d1
    let s3 ← firm.dispute.rows.sub_residues base s1 s2
    ok (deref_mut_back s3)

/-- [seed_engine::firm::dispute::rows::sub_wide]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.sub_wide_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_sub i1 i2)
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [seed_engine::firm::dispute::rows::sub_wide]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.sub_wide_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.sub_wide_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::sub_wide]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.sub_wide
  (out : Slice Std.U64) (x : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  firm.dispute.rows.sub_wide_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::dispute::rows::add_wide]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.add_wide_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [seed_engine::firm::dispute::rows::add_wide]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.add_wide_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.add_wide_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::add_wide]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.add_wide
  (out : Slice Std.U64) (x : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  firm.dispute.rows.add_wide_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::dispute::rows::wide_points]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.wide_points_loop.body
  (store1 : store.Store) (i : Std.Usize) (i1 : Std.U8)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let d ← store.Store.point store1 a
    let s1 ← store.Data.wide d
    let d1 ← store.Store.point store1 b
    let s2 ← store.Data.wide d1
    let s3 ← lam.add_product { m := i, low := i1 } s s1 s2 n
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::rows::wide_points]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.wide_points_loop
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (i : Std.Usize) (i1 : Std.U8)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (n : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.wide_points_loop.body store1 i i1 v
      n iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::wide_points]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.wide_points
  (store1 : store.Store) (base : firm.dispute.field.Base) (line : program.Line)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← base.e.m * line.count
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := alloc.vec.Vec.len line.form.products
  let out1 ←
    firm.dispute.rows.wide_points_loop { start := 0#usize, «end» := i1 } store1
      base.e.m base.e.low line.form.products n out
  let out2 ←
    match line.form.linear with
    | none => ok out1
    | some w =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
      let d ← store.Store.point store1 w
      let s1 ← store.Data.wide d
      let s2 ← firm.dispute.rows.add_wide s s1
      ok (deref_mut_back s2)
  match line.public with
  | none => ok out2
  | some p =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out2)
    let d ← store.Store.public store1 p
    let s1 ← store.Data.wide d
    let s2 ← firm.dispute.rows.sub_wide s s1
    ok (deref_mut_back s2)

/-- [seed_engine::firm::dispute::rows::xor]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.xor_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize out i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [seed_engine::firm::dispute::rows::xor]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.xor_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.xor_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::xor]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.xor
  (out : Slice Std.U64) (x : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  firm.dispute.rows.xor_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::dispute::rows::bit_points]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.bit_points_loop.body
  (store1 : store.Store) (i : Std.Usize) (i1 : Std.U8)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let d ← store.Store.point store1 a
    let s1 ← store.Data.words d
    let d1 ← store.Store.point store1 b
    let s2 ← store.Data.words d1
    let s3 ← bundle.add_product { m := i, low := i1 } s s1 s2
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::rows::bit_points]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.bit_points_loop
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (i : Std.Usize) (i1 : Std.U8)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.rows.bit_points_loop.body store1 i i1 v
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::rows::bit_points]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.bit_points
  (store1 : store.Store) (base : firm.dispute.field.Base) (line : program.Line)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← core.num.Usize.div_ceil line.count 64#usize
  let i1 ← base.e.m * i
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let out1 ←
    match line.dot with
    | none => ok out
    | some d =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let s1 ← terms.dot.points store1 d base.e s
      ok (deref_mut_back s1)
  let i2 := alloc.vec.Vec.len line.form.products
  let out2 ←
    firm.dispute.rows.bit_points_loop { start := 0#usize, «end» := i2 } store1
      base.e.m base.e.low line.form.products out1
  let out3 ←
    match line.form.linear with
    | none => ok out2
    | some w =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out2)
      let d ← store.Store.point store1 w
      let s1 ← store.Data.words d
      let s2 ← firm.dispute.rows.xor s s1
      ok (deref_mut_back s2)
  let out4 ←
    match line.wire with
    | none => ok out3
    | some w =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out3)
      let d ← store.Store.point store1 w
      let s1 ← store.Data.words d
      let s2 ← firm.dispute.rows.xor s s1
      ok (deref_mut_back s2)
  match line.public with
  | none => ok out4
  | some p =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out4)
    let d ← store.Store.public store1 p
    let s1 ← store.Data.words d
    let s2 ← firm.dispute.rows.xor s s1
    ok (deref_mut_back s2)

/-- [seed_engine::firm::dispute::rows::points]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.points
  (store1 : store.Store) (base : firm.dispute.field.Base) (line : program.Line)
  :
  Result store.Data
  := do
  match line.ring with
  | program.Ring.Bit =>
    let v ← firm.dispute.rows.bit_points store1 base line
    ok (store.Data.Words v)
  | program.Ring.Residue =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)
  | program.Ring.K =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)
  | program.Ring.F =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)
  | program.Ring.Z n =>
    let v ← firm.dispute.rows.wide_points store1 base line n
    ok (store.Data.Wide v)
  | program.Ring.L _ =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)
  | program.Ring.P =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)
  | program.Ring.Six =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)
  | program.Ring.Short =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)
  | program.Ring.P26 =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)
  | program.Ring.Large =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)
  | program.Ring.Large6 =>
    let v ← firm.dispute.rows.residue_points store1 base line
    ok (store.Data.Residues v)

/-- [seed_engine::firm::dispute::rows::own_rows]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.own_rows
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (p : (program.Line × Std.Usize)) (w : Slice T)
  (range : (Std.Usize × Std.Usize)) (kept : (Std.Usize × store.Data)) :
  Result (T × (Std.Usize × store.Data))
  := do
  let (line, i) := p
  let (i1, i2) := range
  if i1 = 0#usize
  then
    if i2 = line.count
    then
      let t ← firm.dispute.rows.all_rows fieldWholeInst v line w
      ok (t, kept)
    else
      let r ← fieldWholeInst.RING
      let base ← firm.dispute.field.Base.of v.plan.terms r
      let (i3, _) := kept
      let (i4, d) ←
        if i3 != i
        then do
             let d1 ← firm.dispute.rows.points v.store base line
             ok (i, d1)
        else ok kept
      let t ← firm.dispute.rows.some_rows fieldWholeInst base line d w range
      ok (t, (i4, d))
  else
    let r ← fieldWholeInst.RING
    let base ← firm.dispute.field.Base.of v.plan.terms r
    let (i3, _) := kept
    let (i4, d) ←
      if i3 != i
      then do
           let d1 ← firm.dispute.rows.points v.store base line
           ok (i, d1)
      else ok kept
    let t ← firm.dispute.rows.some_rows fieldWholeInst base line d w range
    ok (t, (i4, d))

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::add]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.Rows.add
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.rows.Rows T) (v : firm.dispute.sums.View)
  (i : Std.Usize) (range : (Std.Usize × Std.Usize))
  (kept : (Std.Usize × store.Data)) (sums : Slice T) :
  Result ((Std.Usize × store.Data) × (Slice T))
  := do
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.lines i
  let line ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
      v.plan.lines i1
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts i
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      self.weights { start := i2 }
  let b ← program.Ring.whole line.ring
  if b
  then
    let sums1 ← firm.dispute.rows.add_rows fieldWholeInst v line w range sums
    ok (kept, sums1)
  else
    let slot ← lift (core.option.Option.unwrap_or line.slot 0#usize)
    let s := alloc.vec.Vec.deref line.parts
    let sums1 ←
      firm.dispute.rows.add_parts fieldWholeInst v (line, s) w range sums
    let t ← Slice.index_usize sums1 slot
    let (t1, kept1) ←
      firm.dispute.rows.own_rows fieldWholeInst v (line, i) w range kept
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.plus t t1
    let sums2 ← Slice.update sums1 slot t2
    ok (kept1, sums2)

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::find]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.Rows.find
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.rows.Rows T) (row : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let s := alloc.vec.Vec.deref self.before
  let i ← firm.dispute.sums.last_to s row
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.before i
  let i2 ← row - i1
  ok (i, i2)

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::range]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.Rows.range_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.rows.Rows T) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) («to» : Std.Usize) (kept : (Std.Usize × store.Data))
  (sums : alloc.vec.Vec T) («at» : Std.Usize) :
  Result (ControlFlow ((Std.Usize × store.Data) × (alloc.vec.Vec T) ×
    Std.Usize) ((alloc.vec.Vec T) × (Std.Usize × store.Data)))
  := do
  if «at» < «to»
  then
    let (i1, lane) ← firm.dispute.rows.Rows.find fieldWholeInst self «at»
    let i2 ← i1 + 1#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.before i2
    let «end» ← firm.dispute.sums.lower «to» i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.before i1
    let i5 ← «end» - i4
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let (kept1, s3) ←
      firm.dispute.rows.Rows.add fieldWholeInst self
        { plan := p, store := s, rid := a, views := s1, without := i } i1
        (lane, i5) kept s2
    let sums1 := deref_mut_back s3
    ok (cont (kept1, sums1, «end»))
  else ok (done (sums, kept))

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::range]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.Rows.range_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.rows.Rows T) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) («to» : Std.Usize) (kept : (Std.Usize × store.Data))
  (sums : alloc.vec.Vec T) («at» : Std.Usize) :
  Result ((alloc.vec.Vec T) × (Std.Usize × store.Data))
  := do
  loop
    (fun (kept1, sums1, at1) => firm.dispute.rows.Rows.range_loop.body
      fieldWholeInst self p s a s1 i «to» kept1 sums1 at1)
    (kept, sums, «at»)

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::range]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.Rows.range
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.rows.Rows T) (v : firm.dispute.sums.View)
  (slots : Std.Usize) (p : (Std.Usize × Std.Usize))
  (kept : (Std.Usize × store.Data)) :
  Result ((alloc.vec.Vec T) × (Std.Usize × store.Data))
  := do
  let («from», «to») := p
  let t ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let sums ←
    alloc.vec.from_elem
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst t
      slots
  firm.dispute.rows.Rows.range_loop fieldWholeInst self v.plan v.store 
    v.rid v.views v.without «to» kept sums «from»

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::terms]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.Rows.terms_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.rows.Rows T) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (cuts : Slice Std.Usize) (factors : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T)
  (kept : (Std.Usize × store.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (Std.Usize × store.Data)) (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i1 := Slice.len factors
    let i2 ← Slice.index_usize cuts k1
    let i3 ← k1 + 1#usize
    let i4 ← Slice.index_usize cuts i3
    let (v, kept1) ←
      firm.dispute.rows.Rows.range fieldWholeInst self
        { plan := p, store := s, rid := a, views := s1, without := i } i1 (i2,
        i4) kept
    let s2 := alloc.vec.Vec.deref v
    let t ← fieldWholeInst.checkBigInst.WholeInst.dot factors s2
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1, kept1))

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::terms]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.Rows.terms_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.rows.Rows T)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (cuts : Slice Std.Usize)
  (factors : Slice T) (out : alloc.vec.Vec T) (kept : (Std.Usize × store.Data))
  :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1, kept1) => firm.dispute.rows.Rows.terms_loop.body
      fieldWholeInst self p s a s1 i cuts factors iter1 out1 kept1)
    (iter, out, kept)

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::terms]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.Rows.terms
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.rows.Rows T) (v : firm.dispute.sums.View)
  (cuts : Slice Std.Usize) (factors : Slice T) :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len cuts
  let out := alloc.vec.Vec.with_capacity T i
  let i1 := Slice.len cuts
  let i2 ← i1 - 1#usize
  firm.dispute.rows.Rows.terms_loop fieldWholeInst
    { start := 0#usize, «end» := i2 } self v.plan v.store v.rid v.views
    v.without cuts factors out (core.num.Usize.MAX, store.Data.None)

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::len]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.Rows.len
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.rows.Rows T) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len self.lines
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.before i

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::new]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.rows.Rows.new_loop.body
  (plan : program.Plan) (lines : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (before : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done before)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        before i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        lines i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i2
    let i3 ← i1 + l.count
    let before1 ← alloc.vec.Vec.push before i3
    ok (cont (iter1, before1))

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::new]: loop 0:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.rows.Rows.new_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (lines : alloc.vec.Vec Std.Usize) (before : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, before1) => firm.dispute.rows.Rows.new_loop.body plan lines
      iter1 before1)
    (iter, before)

/-- [seed_engine::firm::dispute::rows::{seed_engine::firm::dispute::rows::Rows<T>}::new]:
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
def _root_.seed_engine.firm.dispute.rows.Rows.new
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (lines : alloc.vec.Vec Std.Usize)
  (starts : alloc.vec.Vec Std.Usize) (weights : alloc.vec.Vec T) :
  Result (firm.dispute.rows.Rows T)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := alloc.vec.Vec.len lines
  let before ←
    firm.dispute.rows.Rows.new_loop { start := 0#usize, «end» := i } plan lines
      ret
  ok { lines, starts, weights, before }

end seed_engine
