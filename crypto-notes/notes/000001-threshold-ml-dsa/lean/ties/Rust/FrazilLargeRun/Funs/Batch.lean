-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLargeRun.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::batch::{impl frazil::tables::Gates<large_engine::program::Wire> for frazil_large::batch::Builder}::keep]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.Insts.FrazilTablesGatesWire.keep
  (self : batch.Builder)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) (linear : Option large_engine.program.Wire) :
  Result (large_engine.program.Wire × batch.Builder)
  := do
  let (w, p) ←
    large_engine.program.Program.keep self { products, linear, star := none }
  ok (w, p)

/-- [frazil_large::batch::{impl frazil::tables::Gates<large_engine::program::Wire> for frazil_large::batch::Builder}::last]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.Insts.FrazilTablesGatesWire.last
  (self : batch.Builder)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) (linear : Option large_engine.program.Wire) :
  Result (large_engine.program.Wire × batch.Builder)
  := do
  batch.Builder.Insts.FrazilTablesGatesWire.keep self products linear

/-- [frazil_large::batch::{impl frazil::tables::Gates<large_engine::program::Wire> for frazil_large::batch::Builder}::sum]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.Insts.FrazilTablesGatesWire.sum_loop.body
  (parts : Slice large_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (large_engine.program.Wire × Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (large_engine.program.Wire × Std.U64))) (alloc.vec.Vec
    (large_engine.program.Wire × Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let w ← Slice.index_usize parts i
    let all1 ← alloc.vec.Vec.push all (w, 1#u64)
    ok (cont (iter1, all1))

/-- [frazil_large::batch::{impl frazil::tables::Gates<large_engine::program::Wire> for frazil_large::batch::Builder}::sum]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.Insts.FrazilTablesGatesWire.sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice large_engine.program.Wire)
  (all : alloc.vec.Vec (large_engine.program.Wire × Std.U64)) :
  Result (alloc.vec.Vec (large_engine.program.Wire × Std.U64))
  := do
  loop
    (fun (iter1, all1) =>
      batch.Builder.Insts.FrazilTablesGatesWire.sum_loop.body parts iter1 all1)
    (iter, all)

/-- [frazil_large::batch::{impl frazil::tables::Gates<large_engine::program::Wire> for frazil_large::batch::Builder}::sum]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.Insts.FrazilTablesGatesWire.sum
  (self : batch.Builder) (parts : Slice large_engine.program.Wire) (one : Bool)
  :
  Result (large_engine.program.Wire × batch.Builder)
  := do
  let i := Slice.len parts
  let all :=
    alloc.vec.Vec.with_capacity (large_engine.program.Wire × Std.U64) i
  let i1 := Slice.len parts
  let all1 ←
    batch.Builder.Insts.FrazilTablesGatesWire.sum_loop
      { start := 0#usize, «end» := i1 } parts all
  let s := alloc.vec.Vec.deref all1
  let i2 ← lift (UScalar.cast_fromBool .U64 one)
  let (w, p) ← large_engine.program.Program.sum self s i2
  ok (w, p)

/-- Trait implementation: [frazil_large::batch::{impl frazil::tables::Gates<large_engine::program::Wire> for frazil_large::batch::Builder}]
    Source: 'frazil-large/src/batch.rs' -/
@[reducible]
def _root_.frazil_large.batch.Builder.Insts.FrazilTablesGatesWire : frazil.tables.Gates
  batch.Builder large_engine.program.Wire := {
  coremarkerCopyInst := large_engine.program.Wire.Insts.CoreMarkerCopy
  sum := batch.Builder.Insts.FrazilTablesGatesWire.sum
  keep := batch.Builder.Insts.FrazilTablesGatesWire.keep
  last := batch.Builder.Insts.FrazilTablesGatesWire.last
}

/-- [frazil_large::batch::wire_of]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.wire_of
  (value : frazil.tables.Value large_engine.program.Wire)
  (fixed : Array large_engine.program.Wire 2#usize) :
  Result large_engine.program.Wire
  := do
  match value with
  | frazil.tables.Value.Fixed one =>
    let i ← lift (UScalar.cast_fromBool .Usize one)
    Array.index_usize fixed i
  | frazil.tables.Value.Bits w => ok w

/-- [frazil_large::batch::{frazil_large::batch::Builder}::bits]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.bits_loop.body
  (lanes : Std.Usize) (all : large_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (p : large_engine.program.Program)
  (out : alloc.vec.Vec large_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    large_engine.program.Program × (alloc.vec.Vec large_engine.program.Wire))
    (large_engine.program.Program × (alloc.vec.Vec large_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, out))
  | some i =>
    let i1 ← i * lanes
    let (w, p1) ← large_engine.program.Program.part p all i1 lanes
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, p1, out1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::bits]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.bits_loop
  (iter : core.ops.range.Range Std.Usize) (p : large_engine.program.Program)
  (lanes : Std.Usize) (all : large_engine.program.Wire)
  (out : alloc.vec.Vec large_engine.program.Wire) :
  Result (large_engine.program.Program × (alloc.vec.Vec
    large_engine.program.Wire))
  := do
  loop
    (fun (iter1, p1, out1) => batch.Builder.bits_loop.body lanes all iter1 p1
      out1)
    (iter, p, out)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::bits]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.bits
  (self : batch.Builder) (count : Std.Usize) (lanes : Std.Usize) :
  Result ((alloc.vec.Vec large_engine.program.Wire) × batch.Builder)
  := do
  let i ← count * lanes
  let (all, p) ←
    large_engine.program.Program.source self large_engine.base.Ring.Bit
      large_engine.program.Shape.Lanes i
  let out := alloc.vec.Vec.with_capacity large_engine.program.Wire count
  let (p1, out1) ←
    batch.Builder.bits_loop { start := 0#usize, «end» := count } p lanes all
      out
  ok (out1, p1)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::weighed]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.weighed
  (self : batch.Builder) (lift1 : large_engine.program.Lifted)
  (weight : Std.U64) :
  Result ((large_engine.program.Wire × large_engine.program.Wire) ×
    batch.Builder)
  := do
  let (p, p1) ← large_engine.program.Program.weighed self lift1 weight
  ok (p, p1)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::raise]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.raise_loop.body
  (ring : large_engine.base.Ring) (lanes : Std.Usize)
  (further : Option large_engine.program.Wire)
  (sums : alloc.vec.Vec (frazil.tables.Terms large_engine.program.Wire))
  (self : batch.Builder)
  (out : alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire))
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (frazil.tables.Terms
    large_engine.program.Wire)) × batch.Builder × (alloc.vec.Vec
    (large_engine.program.Wire × large_engine.program.Wire)) × Std.Usize)
    (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire))))
  := do
  let (o, sums1) ← alloc.vec.Vec.pop Global sums
  match o with
  | none => ok (done (self, out))
  | some sum =>
    let ((products, linear), self1) ←
      frazil.tables.Terms.form large_engine.program.Wire.Insts.CoreMarkerCopy
        batch.Builder.Insts.FrazilTablesGatesWire sum self further
    let i ← large_engine.base.Ring.bits ring
    let i1 ← i - «at»
    let (lifted, p) ←
      large_engine.program.Program.lift self1 ring i1 (some
        { products, linear, star := none }) lanes
    let i2 ← 1#u64 <<< «at»
    let (p1, self2) ← batch.Builder.weighed p lifted i2
    let out1 ← alloc.vec.Vec.push out p1
    let at1 ← «at» + 1#usize
    ok (cont (sums1, self2, out1, at1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::raise]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.raise_loop
  (sums : alloc.vec.Vec (frazil.tables.Terms large_engine.program.Wire))
  (self : batch.Builder) (ring : large_engine.base.Ring) (lanes : Std.Usize)
  (further : Option large_engine.program.Wire)
  (out : alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire))
  («at» : Std.Usize) :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire)))
  := do
  loop
    (fun (sums1, self1, out1, at1) => batch.Builder.raise_loop.body ring lanes
      further sums1 self1 out1 at1)
    (sums, self, out, «at»)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::raise]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.raise
  (self : batch.Builder) (t : (large_engine.base.Ring × Std.Usize × Std.Usize))
  (sums : alloc.vec.Vec (frazil.tables.Terms large_engine.program.Wire))
  (further : Option large_engine.program.Wire)
  (out : alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire))
  :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire)))
  := do
  let (ring, low, lanes) := t
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
  let s1 ← lift (core.slice.Slice.reverse s)
  let sums1 := deref_mut_back s1
  batch.Builder.raise_loop sums1 self ring lanes further out low

/-- [frazil_large::batch::{frazil_large::batch::Builder}::lift]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.lift
  (self : batch.Builder)
  (on : (large_engine.base.Ring × Std.Usize × Std.Usize))
  (sums : alloc.vec.Vec (frazil.tables.Terms large_engine.program.Wire))
  (further : Option large_engine.program.Wire)
  (out : alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire))
  :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire)))
  := do
  batch.Builder.raise self on sums further out

/-- [frazil_large::batch::{frazil_large::batch::Builder}::by_set]: loop body 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.by_set_loop0_loop0.body
  (parts : Slice (large_engine.program.Wire × Std.Usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (all : alloc.vec.Vec large_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec large_engine.program.Wire)) (batch.Builder × (alloc.vec.Vec
    large_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, all))
  | some k =>
    let (w, _) ← Slice.index_usize parts k
    let (_, i1) ← Slice.index_usize parts k
    let i2 ← i * i1
    let (_, i3) ← Slice.index_usize parts k
    let (w1, p) ← large_engine.program.Program.part self w i2 i3
    let all1 ← alloc.vec.Vec.push all w1
    ok (cont (iter1, p, all1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::by_set]: loop 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.by_set_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (parts : Slice (large_engine.program.Wire × Std.Usize))
  (all : alloc.vec.Vec large_engine.program.Wire) (i : Std.Usize) :
  Result (batch.Builder × (alloc.vec.Vec large_engine.program.Wire))
  := do
  loop
    (fun (iter1, self1, all1) => batch.Builder.by_set_loop0_loop0.body parts i
      iter1 self1 all1)
    (iter, self, all)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::by_set]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.by_set_loop0.body
  (parts : Slice (large_engine.program.Wire × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (all : alloc.vec.Vec large_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec large_engine.program.Wire)) (batch.Builder × (alloc.vec.Vec
    large_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, all))
  | some i =>
    let i1 := Slice.len parts
    let (self1, all1) ←
      batch.Builder.by_set_loop0_loop0 { start := 0#usize, «end» := i1 } self
        parts all i
    ok (cont (iter1, self1, all1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::by_set]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.by_set_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (parts : Slice (large_engine.program.Wire × Std.Usize))
  (all : alloc.vec.Vec large_engine.program.Wire) :
  Result (batch.Builder × (alloc.vec.Vec large_engine.program.Wire))
  := do
  loop
    (fun (iter1, self1, all1) => batch.Builder.by_set_loop0.body parts iter1
      self1 all1)
    (iter, self, all)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::by_set]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.by_set
  (self : batch.Builder)
  (parts : Slice (large_engine.program.Wire × Std.Usize)) (sets : Std.Usize) :
  Result (large_engine.program.Wire × batch.Builder)
  := do
  let i := Slice.len parts
  let i1 ← sets * i
  let all := alloc.vec.Vec.with_capacity large_engine.program.Wire i1
  let (self1, all1) ←
    batch.Builder.by_set_loop0 { start := 0#usize, «end» := sets } self parts
      all
  let s := alloc.vec.Vec.deref all1
  let (w, p) ← large_engine.program.Program.join self1 s
  ok (w, p)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::filled]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.filled_loop.body
  (fold : Std.Usize) (run : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lanes : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Bool))) (alloc.vec.Vec (Std.Usize × Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some i =>
    let i1 ← i % 256#usize
    if i1 < run
    then
      let i2 ← i / 256#usize
      let i3 ← i2 * run
      let i4 ← i % 256#usize
      let i5 ← i3 + i4
      let lanes1 ← alloc.vec.Vec.push lanes (i5, false)
      ok (cont (iter1, lanes1))
    else
      let i2 ← profile.BOTH / fold
      let lanes1 ← alloc.vec.Vec.push lanes (i2, false)
      ok (cont (iter1, lanes1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::filled]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.filled_loop
  (iter : core.ops.range.Range Std.Usize) (fold : Std.Usize) (run : Std.Usize)
  (lanes : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (alloc.vec.Vec (Std.Usize × Bool))
  := do
  loop
    (fun (iter1, lanes1) => batch.Builder.filled_loop.body fold run iter1
      lanes1)
    (iter, lanes)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::filled]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.filled
  (self : batch.Builder) (x : large_engine.program.Wire) (fold : Std.Usize) :
  Result (large_engine.program.Wire × batch.Builder)
  := do
  if fold = 1#usize
  then ok (x, self)
  else
    let (first, p) ← large_engine.program.Program.part self x 0#usize 1#usize
    let run ← 256#usize / fold
    let lanes := alloc.vec.Vec.with_capacity (Std.Usize × Bool) profile.BOTH
    let s ← lift (Array.to_slice (Array.make 1#usize [ (first, 0#u64) ]))
    let (zero, p1) ← large_engine.program.Program.sum p s 0#u64
    let lanes1 ←
      batch.Builder.filled_loop { start := 0#usize, «end» := profile.BOTH }
        fold run lanes
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ x, zero ]))
    let (both, p2) ← large_engine.program.Program.join p1 s1
    let (x1, p3) ← large_engine.program.Program.pick p2 both lanes1
    ok (x1, p3)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::nonce]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.nonce_loop.body
  (sets : Std.Usize) (fold : Std.Usize) (short : Bool)
  (k : frazil.tables.Constants) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder)
  (parts : alloc.vec.Vec (large_engine.program.Wire × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec (large_engine.program.Wire × Std.Usize))) (batch.Builder ×
    (alloc.vec.Vec (large_engine.program.Wire × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, parts))
  | some a =>
    let i ← Array.index_usize profile.PLACES a
    let i1 ← i * sets
    let lanes ← i1 / fold
    let t ← Array.index_usize k.cells a
    let width ← frazil.tables.Table.index t
    let t1 ← Array.index_usize k.cells a
    let i2 ← width + t1.bits
    let (fair, self1) ← batch.Builder.bits self i2 lanes
    let s := alloc.vec.Vec.deref fair
    let width1 ← if short
                 then ok width
                 else width - 1#usize
    let (index, rest) ← core.slice.Slice.split_at s width1
    let (self2, sums) ←
      if short
      then
        do
        let t2 ← Array.index_usize k.cells a
        let v ← frazil.tables.digits width
        let s1 := alloc.vec.Vec.deref v
        let (sums1, self3) ←
          frazil.tables.alias batch.Builder.Insts.FrazilTablesGatesWire self1
            t2 s1 index rest
        ok (self3, sums1)
      else
        do
        let v ← Array.index_usize k.rows a
        let s1 := alloc.vec.Vec.deref v
        let (sums1, self3) ←
          frazil.tables.rows batch.Builder.Insts.FrazilTablesGatesWire self1 s1
            index rest
        ok (self3, sums1)
    let i3 ← 17#usize - a
    let (sign, p) ←
      large_engine.program.Program.lift self2 large_engine.base.Ring.Small i3
        none lanes
    let i4 ← 1#u64 <<< width
    let i5 ← i4 - 1#u64
    let i6 ← i5 <<< a
    let i7 ← core.num.U64.wrapping_neg i6
    let (p1, self3) ← batch.Builder.weighed p sign i7
    let products ←
      alloc.vec.Vec.push (alloc.vec.Vec.new (large_engine.program.Wire ×
        large_engine.program.Wire)) p1
    let (self4, products1) ←
      batch.Builder.lift self3 (large_engine.base.Ring.Small, a, lanes) sums
        (some sign.bit) products
    let (w, self5) ←
      batch.Builder.Insts.FrazilTablesGatesWire.keep self4 products1 none
    let i8 ← Array.index_usize profile.PLACES a
    let i9 ← i8 / fold
    let parts1 ← alloc.vec.Vec.push parts (w, i9)
    ok (cont (iter1, self5, parts1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::nonce]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.nonce_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (sets : Std.Usize) (fold : Std.Usize) (short : Bool)
  (k : frazil.tables.Constants)
  (parts : alloc.vec.Vec (large_engine.program.Wire × Std.Usize)) :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    Std.Usize)))
  := do
  loop
    (fun (iter1, self1, parts1) => batch.Builder.nonce_loop.body sets fold
      short k iter1 self1 parts1)
    (iter, self, parts)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::nonce]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.nonce
  (self : batch.Builder) (sets : Std.Usize) (fold : Std.Usize) (short : Bool) :
  Result (large_engine.program.Wire × batch.Builder)
  := do
  let k ← frazil.tables.constants frazil.profile.Row.Three
  let (self1, parts) ←
    batch.Builder.nonce_loop { start := 0#usize, «end» := 2#usize } self sets
      fold short k (alloc.vec.Vec.new (large_engine.program.Wire × Std.Usize))
  let s := alloc.vec.Vec.deref parts
  batch.Builder.by_set self1 s sets

/-- [frazil_large::batch::{frazil_large::batch::Builder}::nonces]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.nonces
  (self : batch.Builder) (p : profile.Profile) (order : items.Order) :
  Result ((alloc.vec.Vec large_engine.program.Wire) × batch.Builder)
  := do
  let fold ← items.Order.fold order p
  let i ← items.Order.sets order p
  let (x, self1) ← batch.Builder.nonce self i fold order.short
  let (s, p1) ←
    large_engine.program.Program.given self1 large_engine.base.Ring.Small
      large_engine.program.Shape.Equal profile.BOTH
  let (w, self2) ← batch.Builder.filled p1 x fold
  let f ← large_engine.program.Form.Insts.CoreDefaultDefault.default
  let (u, p2) ←
    large_engine.program.Program.keep_values self2
      {
        f
          with
          star := (some { x := w, s, period := 256#usize, runs := 11#usize })
      } large_engine.program.To.Rows
  let i1 ← profile.Profile.turns p
  let i2 ← profile.Profile.bundles p
  let i3 ← order.count * i2
  let (mu, p3) ←
    large_engine.program.Program.source p2 large_engine.base.Ring.Q
      (large_engine.program.Shape.Low i1) i3
  let i4 ← p.t + 1#usize
  let i5 ← order.count * i4
  let i6 ← i5 * profile.WHOLE
  let (w1, p4) ←
    large_engine.program.Program.source p3 large_engine.base.Ring.Bit
      large_engine.program.Shape.OneWhole i6
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ x, u, mu, w1 ] : Array
      large_engine.program.Wire 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok (ret, p4)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::turns]: loop body 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.turns_loop0_loop0.body
  (p : profile.Profile) (turns : Std.Usize) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lanes : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Bool))) (alloc.vec.Vec (Std.Usize × Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some i =>
    let i1 ← profile.Profile.bundles p
    let turn ← i / i1
    let i2 ← profile.Profile.bundles p
    let i3 ← i % i2
    let i4 ← turns * i3
    let «at» ← i4 + slot
    let i5 ← «at» % 256#usize
    let i6 ← lift (UScalar.cast_fromBool .Usize (i5 < turn))
    let i7 ← 256#usize * i6
    let i8 ← «at» + i7
    let i9 ← i8 - turn
    let lanes1 ← alloc.vec.Vec.push lanes (i9, i5 < turn)
    ok (cont (iter1, lanes1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::turns]: loop 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.turns_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (turns : Std.Usize) (slot : Std.Usize)
  (lanes : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (alloc.vec.Vec (Std.Usize × Bool))
  := do
  loop
    (fun (iter1, lanes1) => batch.Builder.turns_loop0_loop0.body p turns slot
      iter1 lanes1)
    (iter, lanes)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::turns]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.turns_loop0.body
  (p : profile.Profile) (picks : large_engine.program.Wire)
  (key1 : large_engine.program.Wire) (turns : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire)))
    (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, products))
  | some slot =>
    let i ← Array.index_usize profile.PLACES 0#usize
    let lanes := alloc.vec.Vec.with_capacity (Std.Usize × Bool) i
    let i1 ← Array.index_usize profile.PLACES 0#usize
    let lanes1 ←
      batch.Builder.turns_loop0_loop0 { start := 0#usize, «end» := i1 } p turns
        slot lanes
    let i2 ← Array.index_usize profile.PLACES 0#usize
    let v ←
      alloc.vec.from_elem (BuiltinClone (Std.Usize × Bool)) (slot, false) i2
    let (w, p1) ← large_engine.program.Program.pick self picks v
    let (w1, p2) ← large_engine.program.Program.pick p1 key1 lanes1
    let products1 ← alloc.vec.Vec.push products (w, w1)
    ok (cont (iter1, p2, products1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::turns]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.turns_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (p : profile.Profile) (picks : large_engine.program.Wire)
  (key1 : large_engine.program.Wire) (turns : Std.Usize)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire)))
  := do
  loop
    (fun (iter1, self1, products1) => batch.Builder.turns_loop0.body p picks
      key1 turns iter1 self1 products1)
    (iter, self, products)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::turns]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.turns
  (self : batch.Builder) (p : profile.Profile)
  (picks : large_engine.program.Wire) (key1 : large_engine.program.Wire) :
  Result (large_engine.program.Wire × batch.Builder)
  := do
  let turns ← profile.Profile.turns p
  let (self1, products) ←
    batch.Builder.turns_loop0 { start := 0#usize, «end» := turns } self p picks
      key1 turns (alloc.vec.Vec.new (large_engine.program.Wire ×
      large_engine.program.Wire))
  batch.Builder.Insts.FrazilTablesGatesWire.keep self1 products none

/-- [frazil_large::batch::{frazil_large::batch::Builder}::load]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.load_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (order : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Bool))) (alloc.vec.Vec (Std.Usize × Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some i =>
    let i1 ← i % 4#usize
    let i2 ← profile.BOTH / 4#usize
    let i3 ← i1 * i2
    let i4 ← i / 4#usize
    let i5 ← i3 + i4
    let order1 ← alloc.vec.Vec.push order (i5, false)
    ok (cont (iter1, order1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::load]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.load_loop
  (iter : core.ops.range.Range Std.Usize)
  (order : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (alloc.vec.Vec (Std.Usize × Bool))
  := do
  loop
    (fun (iter1, order1) => batch.Builder.load_loop.body iter1 order1)
    (iter, order)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::load]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.load
  (self : batch.Builder) (p : profile.Profile) :
  Result ((alloc.vec.Vec large_engine.program.Wire) × batch.Builder)
  := do
  let i ← profile.BOTH / 4#usize
  let (ring, p1) ←
    large_engine.program.Program.given self large_engine.base.Ring.Small
      large_engine.program.Shape.OneLanes i
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let (long, p2) ←
    large_engine.program.Program.given p1 large_engine.base.Ring.Q
      large_engine.program.Shape.OnePlain i1
  let i2 ← profile.Profile.turns p
  let (picks, p3) ←
    large_engine.program.Program.given p2 large_engine.base.Ring.Q
      large_engine.program.Shape.Lanes i2
  let f ← large_engine.program.Form.Insts.CoreDefaultDefault.default
  let (equal, p4) ←
    large_engine.program.Program.keep_values p3
      { f with linear := (some ring) } large_engine.program.To.Load
  let f1 ← large_engine.program.Form.Insts.CoreDefaultDefault.default
  let (key1, p5) ←
    large_engine.program.Program.keep_values p4
      { f1 with linear := (some long) } large_engine.program.To.Load
  let order := alloc.vec.Vec.with_capacity (Std.Usize × Bool) profile.BOTH
  let order1 ←
    batch.Builder.load_loop { start := 0#usize, «end» := profile.BOTH } order
  let (w, p6) ← large_engine.program.Program.pick p5 equal order1
  let (w1, self1) ← batch.Builder.turns p6 p picks key1
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ w, w1 ] : Array
      large_engine.program.Wire 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok (ret, self1)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::number]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.number_loop0.body
  (sets : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) (cell : alloc.vec.Vec large_engine.program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire)) ×
    (alloc.vec.Vec large_engine.program.Wire)) (batch.Builder × (alloc.vec.Vec
    (large_engine.program.Wire × large_engine.program.Wire)) × (alloc.vec.Vec
    large_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, products, cell))
  | some i =>
    let i1 ← 64#usize - i
    let (lift1, p) ←
      large_engine.program.Program.lift self large_engine.base.Ring.Wide i1
        none sets
    let i2 ← 1#u64 <<< i
    let (p1, self1) ← batch.Builder.weighed p lift1 i2
    let products1 ← alloc.vec.Vec.push products p1
    if i >= 57#usize
    then
      let cell1 ← alloc.vec.Vec.push cell lift1.bit
      ok (cont (iter1, self1, products1, cell1))
    else ok (cont (iter1, self1, products1, cell))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::number]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.number_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (sets : Std.Usize)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) (cell : alloc.vec.Vec large_engine.program.Wire)
  :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire)) × (alloc.vec.Vec large_engine.program.Wire))
  := do
  loop
    (fun (iter1, self1, products1, cell1) => batch.Builder.number_loop0.body
      sets iter1 self1 products1 cell1)
    (iter, self, products, cell)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::number]: loop body 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.number_loop1.body
  (sets : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder)
  (less : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire)))
    (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, less))
  | some i =>
    let i1 ← 64#usize - i
    let (lift1, p) ←
      large_engine.program.Program.lift self large_engine.base.Ring.Wide i1
        none sets
    let i2 ← 1#u64 <<< i
    let (p1, self1) ← batch.Builder.weighed p lift1 i2
    let less1 ← alloc.vec.Vec.push less p1
    ok (cont (iter1, self1, less1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::number]: loop 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.number_loop1
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (sets : Std.Usize)
  (less : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire)))
  := do
  loop
    (fun (iter1, self1, less1) => batch.Builder.number_loop1.body sets iter1
      self1 less1)
    (iter, self, less)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::number]: loop body 2:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.number_loop2.body
  (sets : Std.Usize) (v : alloc.vec.Vec frazil.tables.Table)
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (less : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire)) ×
    Std.Usize) (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, less))
  | some d =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.tables.Table) v d
    let width ← frazil.tables.Table.index t
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.tables.Table) v d
    let i ← frazil.tables.Table.index t1
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.tables.Table) v d
    let i1 ← i + t2.bits
    let (bits, self1) ← batch.Builder.bits self i1 sets
    let t3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.tables.Table) v d
    let v1 ← frazil.tables.digits width
    let s := alloc.vec.Vec.deref v1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        large_engine.program.Wire) bits { «end» := width }
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        large_engine.program.Wire) bits { start := width }
    let (sums, self2) ←
      frazil.tables.alias batch.Builder.Insts.FrazilTablesGatesWire self1 t3 s
        s1 s2
    let (self3, less1) ←
      batch.Builder.lift self2 (large_engine.base.Ring.Wide, «at», sets) sums
        none less
    let at1 ← «at» + width
    ok (cont (iter1, self3, less1, at1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::number]: loop 2:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.number_loop2
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (sets : Std.Usize) (v : alloc.vec.Vec frazil.tables.Table)
  (less : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) («at» : Std.Usize) :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire)))
  := do
  loop
    (fun (iter1, self1, less1, at1) => batch.Builder.number_loop2.body sets v
      iter1 self1 less1 at1)
    (iter, self, less, «at»)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::number]: loop body 3:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.number_loop3.body
  (less : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire)))
    (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, products))
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (large_engine.program.Wire × large_engine.program.Wire)) less i
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (large_engine.program.Wire × large_engine.program.Wire)) less i
    let s ←
      lift (Array.to_slice (Array.make 1#usize [ (w1, core.num.U64.MAX) ]))
    let (w2, p) ← large_engine.program.Program.sum self s 0#u64
    let products1 ← alloc.vec.Vec.push products (w, w2)
    ok (cont (iter1, p, products1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::number]: loop 3:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.number_loop3
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire))
  (less : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire)))
  := do
  loop
    (fun (iter1, self1, products1) => batch.Builder.number_loop3.body less
      iter1 self1 products1)
    (iter, self, products)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::number]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.number
  (self : batch.Builder) (sets : Std.Usize) :
  Result ((large_engine.program.Form × (alloc.vec.Vec
    large_engine.program.Wire)) × batch.Builder)
  := do
  let k ← frazil.tables.constants frazil.profile.Row.Three
  let (self1, products, cell) ←
    batch.Builder.number_loop0 { start := 0#usize, «end» := 64#usize } self
      sets (alloc.vec.Vec.new (large_engine.program.Wire ×
      large_engine.program.Wire)) (alloc.vec.Vec.new large_engine.program.Wire)
  let (self2, less) ←
    batch.Builder.number_loop1 { start := 22#usize, «end» := 43#usize } self1
      sets (alloc.vec.Vec.new (large_engine.program.Wire ×
      large_engine.program.Wire))
  let i := alloc.vec.Vec.len k.digits
  let (self3, less1) ←
    batch.Builder.number_loop2 { start := 0#usize, «end» := i } self2 sets
      k.digits less 43#usize
  let i1 := alloc.vec.Vec.len less1
  let (self4, products1) ←
    batch.Builder.number_loop3 { start := 0#usize, «end» := i1 } self3 products
      less1
  let f ← large_engine.program.Form.Insts.CoreDefaultDefault.default
  ok (({ f with products := products1 }, cell), self4)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::verdicts]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.Builder.verdicts_loop.body
  (hot : alloc.vec.Vec (frazil.tables.Value large_engine.program.Wire))
  (steps : alloc.vec.Vec (frazil.tables.Value large_engine.program.Wire))
  (fixed : Array large_engine.program.Wire 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec (large_engine.program.Wire × Std.Usize))
  (right : alloc.vec.Vec (large_engine.program.Wire × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (large_engine.program.Wire × Std.Usize)) × (alloc.vec.Vec
    (large_engine.program.Wire × Std.Usize))) ((alloc.vec.Vec
    (large_engine.program.Wire × Std.Usize)) × (alloc.vec.Vec
    (large_engine.program.Wire × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right))
  | some i =>
    let step ←
      if i <= profile.AHEAD
      then ok (frazil.tables.Value.Fixed true)
      else
        do
        let i1 ← profile.CELLS - i
        let i2 ← i1 - 1#usize
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (frazil.tables.Value large_engine.program.Wire)) steps i2
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.tables.Value large_engine.program.Wire)) hot i
    let w ← batch.wire_of v fixed
    let left1 ← alloc.vec.Vec.push left (w, 1#usize)
    let w1 ← batch.wire_of step fixed
    let right1 ← alloc.vec.Vec.push right (w1, 1#usize)
    ok (cont (iter1, left1, right1))

/-- [frazil_large::batch::{frazil_large::batch::Builder}::verdicts]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.Builder.verdicts_loop
  (iter : core.ops.range.Range Std.Usize)
  (hot : alloc.vec.Vec (frazil.tables.Value large_engine.program.Wire))
  (steps : alloc.vec.Vec (frazil.tables.Value large_engine.program.Wire))
  (fixed : Array large_engine.program.Wire 2#usize)
  (left : alloc.vec.Vec (large_engine.program.Wire × Std.Usize))
  (right : alloc.vec.Vec (large_engine.program.Wire × Std.Usize)) :
  Result ((alloc.vec.Vec (large_engine.program.Wire × Std.Usize)) ×
    (alloc.vec.Vec (large_engine.program.Wire × Std.Usize)))
  := do
  loop
    (fun (iter1, left1, right1) => batch.Builder.verdicts_loop.body hot steps
      fixed iter1 left1 right1)
    (iter, left, right)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::verdicts]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.verdicts
  (self : batch.Builder) (cell : Slice large_engine.program.Wire)
  (sets : Std.Usize) :
  Result (large_engine.program.Form × batch.Builder)
  := do
  let k ← frazil.tables.constants frazil.profile.Row.Three
  let i ← 7#usize + k.top.bits
  let (bits, self1) ← batch.Builder.bits self i sets
  let s := alloc.vec.Vec.deref bits
  let (s1, s2) ← core.slice.Slice.split_at s 7#usize
  let (made, self2) ←
    frazil.tables.factors batch.Builder.Insts.FrazilTablesGatesWire self1 
      k.top profile.AHEAD cell (s1, s2)
  let hot ← Array.index_usize made 0#usize
  let steps ← Array.index_usize made 1#usize
  let w ← Slice.index_usize cell 0#usize
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ (w, 0#u64) ]))
  let (w1, p) ← large_engine.program.Program.sum self2 s3 0#u64
  let w2 ← Slice.index_usize cell 0#usize
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ (w2, 0#u64) ]))
  let (w3, p1) ← large_engine.program.Program.sum p s4 1#u64
  let left :=
    alloc.vec.Vec.with_capacity (large_engine.program.Wire × Std.Usize)
      profile.CELLS
  let right :=
    alloc.vec.Vec.with_capacity (large_engine.program.Wire × Std.Usize)
      profile.CELLS
  let (left1, right1) ←
    batch.Builder.verdicts_loop { start := 0#usize, «end» := profile.CELLS }
      hot steps (Array.make 2#usize [ w1, w3 ]) left right
  let s5 := alloc.vec.Vec.deref left1
  let (x, self3) ← batch.Builder.by_set p1 s5 sets
  let s6 := alloc.vec.Vec.deref right1
  let (s7, self4) ← batch.Builder.by_set self3 s6 sets
  let f ← large_engine.program.Form.Insts.CoreDefaultDefault.default
  ok
    ({
       f
         with
         star :=
           (some { x, s := s7, period := profile.CELLS, runs := 1#usize })
     }, self4)

/-- [frazil_large::batch::{frazil_large::batch::Builder}::kits]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Builder.kits
  (self : batch.Builder) (p : profile.Profile) (order : items.Order) :
  Result ((alloc.vec.Vec large_engine.program.Wire) × batch.Builder)
  := do
  let i ← items.Order.sets order p
  let ((form, cell), self1) ← batch.Builder.number self i
  let (rho, p1) ←
    large_engine.program.Program.keep_values self1 form
      large_engine.program.To.Slots
  let s := alloc.vec.Vec.deref cell
  let i1 ← items.Order.sets order p
  let (form1, self2) ← batch.Builder.verdicts p1 s i1
  let (verdicts, p2) ←
    large_engine.program.Program.keep_values self2 form1
      large_engine.program.To.Plain
  let (w, p3) ←
    large_engine.program.Program.source p2 large_engine.base.Ring.Wide
      large_engine.program.Shape.OneTrace order.count
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ rho, w, verdicts ] : Array
      large_engine.program.Wire 3#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok (ret, p3)

/-- [frazil_large::batch::layout]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.layout
  (p : profile.Profile) (order : items.Order) :
  Result (core.result.Result ((alloc.vec.Vec large_engine.program.Wire) ×
    large_engine.program.Plan) seed_engine.Abort)
  := do
  let b ← items.Order.fits order
  if b
  then
    let b1 ← items.Order.loads order
    if b1
    then
      if p.absent
      then
        let p1 ← large_engine.program.Program.new p.terms
        let (b2, p2) ←
          if p.groups
          then
            do
            let b3 ← items.Order.attempts order
            let p3 ←
              if b3
              then large_engine.program.Program.on_groups p1
              else ok p1
            ok (true, p3)
          else ok (false, p1)
        let p3 ←
          if p.terms.slots = 1#usize
          then large_engine.program.Program.by_values p2
          else ok p2
        let (c, wires) ←
          if order.kits
          then
            do
            let (wires1, c1) ←
              batch.Builder.kits p3 { p with groups := b2 } order
            ok (c1, wires1)
          else
            do
            let b3 ← items.Order.loads order
            if b3
            then
              let (wires1, c1) ← batch.Builder.load p3 { p with groups := b2 }
              ok (c1, wires1)
            else
              let (wires1, c1) ←
                batch.Builder.nonces p3 { p with groups := b2 } order
              ok (c1, wires1)
        let r ← large_engine.program.Program.finish c
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (wires, val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec large_engine.program.Wire) ×
            large_engine.program.Plan) (core.convert.FromSame
            seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let p1 ← large_engine.program.Program.new p.terms
      let (b2, p2) ←
        if p.groups
        then
          do
          let b3 ← items.Order.attempts order
          let p3 ←
            if b3
            then large_engine.program.Program.on_groups p1
            else ok p1
          ok (true, p3)
        else ok (false, p1)
      let p3 ←
        if p.terms.slots = 1#usize
        then large_engine.program.Program.by_values p2
        else ok p2
      let (c, wires) ←
        if order.kits
        then
          do
          let (wires1, c1) ←
            batch.Builder.kits p3 { p with groups := b2 } order
          ok (c1, wires1)
        else
          do
          let b3 ← items.Order.loads order
          if b3
          then
            let (wires1, c1) ← batch.Builder.load p3 { p with groups := b2 }
            ok (c1, wires1)
          else
            let (wires1, c1) ←
              batch.Builder.nonces p3 { p with groups := b2 } order
            ok (c1, wires1)
      let r ← large_engine.program.Program.finish c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (wires, val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec large_engine.program.Wire) ×
          large_engine.program.Plan) (core.convert.FromSame seed_engine.Abort)
          residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_large::batch::plan]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.plan
  (p : profile.Profile) (order : items.Order) :
  Result (core.result.Result large_engine.program.Plan seed_engine.Abort)
  := do
  let r ← batch.layout p order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, p1) := val
    ok (core.result.Result.Ok p1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      large_engine.program.Plan (core.convert.FromSame seed_engine.Abort)
      residual

/-- [frazil_large::batch::points]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.points
  {B : Type} {Clause0_Clause0_Word : Type} (large_enginebaseHeldInst :
  large_engine.base.Held B Clause0_Clause0_Word) (run : large_engine.run.Run)
  (w : large_engine.program.Wire) :
  Result (core.result.Result (large_engine.base.Planes B Clause0_Clause0_Word)
    seed_engine.Abort)
  := do
  let r ← large_engine.run.Run.output run w
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← large_enginebaseHeldInst.view val
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some x =>
      let p ←
        large_engine.base.Planes.Insts.CoreCloneClone.clone
          large_enginebaseHeldInst.BaseInst.coremarkerCopyInst.cloneInst
          large_enginebaseHeldInst.BaseInst
          large_enginebaseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
          x
      ok (core.result.Result.Ok p)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (large_engine.base.Planes B Clause0_Clause0_Word) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil_large::batch::unfold]: loop body 2:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.unfold_loop0_loop0_loop0.body
  («from» : Slice Std.U32) (shift : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← i + 64#usize
    let i2 ← i1 - shift
    let i3 ← i2 % 64#usize
    let x ← Slice.index_usize «from» i3
    let i4 ←
      if i < shift
      then
        do
        let i5 ← Slice.index_usize «to» i
        ok (core.num.U32.wrapping_sub i5 x)
      else
        do
        let i5 ← Slice.index_usize «to» i
        ok (core.num.U32.wrapping_add i5 x)
    let s ← Slice.update «to» i i4
    ok (cont (iter1, s))

/-- [frazil_large::batch::unfold]: loop 2:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.unfold_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («from» : Slice Std.U32)
  (shift : Std.Usize) («to» : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, to1) => batch.unfold_loop0_loop0_loop0.body «from» shift iter1
      to1)
    (iter, «to»)

/-- [frazil_large::batch::unfold]: loop body 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.unfold_loop0_loop0.body
  (parts : large_engine.base.Planes large_engine.base.Small Std.U32)
  (fold : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : large_engine.base.Planes large_engine.base.Small Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Small Std.U32))
    (large_engine.base.Planes large_engine.base.Small Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let s ←
      large_engine.base.Planes.plane
        large_engine.base.Small.Insts.Large_engineBaseBaseU32 parts c
    let i ← 64#usize * v
    let i1 ← v + 1#usize
    let i2 ← 64#usize * i1
    let «from» ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s { start := i, «end» := i2 }
    let i3 ← v % fold
    let i4 ← i3 * 64#usize
    let shift ← i4 / fold
    let (s1, plane_mut_back) ←
      large_engine.base.Planes.plane_mut
        large_engine.base.Small.Insts.Large_engineBaseBaseU32 out c
    let i5 ← v / fold
    let i6 ← 64#usize * i5
    let (s2, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) s1
        { start := i6 }
    let («to», index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s2
        { «end» := 64#usize }
    let to1 ←
      batch.unfold_loop0_loop0_loop0 { start := 0#usize, «end» := 64#usize }
        «from» shift «to»
    let s3 := index_mut_back1 to1
    let s4 := index_mut_back s3
    let out1 := plane_mut_back s4
    ok (cont (iter1, out1))

/-- [frazil_large::batch::unfold]: loop 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.unfold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : large_engine.base.Planes large_engine.base.Small Std.U32)
  (fold : Std.Usize)
  (out : large_engine.base.Planes large_engine.base.Small Std.U32)
  (c : Std.Usize) :
  Result (large_engine.base.Planes large_engine.base.Small Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.unfold_loop0_loop0.body parts fold c iter1
      out1)
    (iter, out)

/-- [frazil_large::batch::unfold]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.unfold_loop0.body
  (parts : large_engine.base.Planes large_engine.base.Small Std.U32)
  (count : Std.Usize) (fold : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : large_engine.base.Planes large_engine.base.Small Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Small Std.U32))
    (large_engine.base.Planes large_engine.base.Small Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← count * fold
    let out1 ←
      batch.unfold_loop0_loop0 { start := 0#usize, «end» := i } parts fold out
        c
    ok (cont (iter1, out1))

/-- [frazil_large::batch::unfold]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.unfold_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : large_engine.base.Planes large_engine.base.Small Std.U32)
  (count : Std.Usize) (fold : Std.Usize)
  (out : large_engine.base.Planes large_engine.base.Small Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Small Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.unfold_loop0.body parts count fold iter1 out1)
    (iter, out)

/-- [frazil_large::batch::unfold]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.unfold
  (parts : large_engine.base.Planes large_engine.base.Small Std.U32)
  (count : Std.Usize) (fold : Std.Usize) :
  Result (large_engine.base.Planes large_engine.base.Small Std.U32)
  := do
  let i ← 64#usize * count
  let out ←
    large_engine.base.Planes.new
      large_engine.base.Small.Insts.Large_engineBaseBaseU32 8#usize i
  batch.unfold_loop0 { start := 0#usize, «end» := 8#usize } parts count fold
    out

/-- [frazil_large::batch::selectors]: loop body 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.selectors_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let a1 ←
      large_engine.points.Terms.slot
        large_engine.base.Q.Insts.Large_engineBaseBaseU32
        { n := i, f := i1, slots := i2, base := i3, numbers := a } s
    let slots1 ← alloc.vec.Vec.push slots a1
    ok (cont (iter1, slots1))

/-- [frazil_large::batch::selectors]: loop 0:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.selectors_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, slots1) => batch.selectors_loop0.body i i1 i2 i3 a iter1
      slots1)
    (iter, slots)

/-- [frazil_large::batch::selectors]: loop body 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_large.batch.selectors_loop1.body
  («by» : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) «by» s
    let i ← Array.index_usize a 0#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out.data s
    let i1 ← lift (UScalar.cast .U32 i)
    let v := index_mut_back i1
    ok (cont (iter1, { out with data := v }))

/-- [frazil_large::batch::selectors]: loop 1:
    Source: 'frazil-large/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_large.batch.selectors_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : large_engine.base.Planes large_engine.base.Q Std.U32)
  («by» : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.selectors_loop1.body «by» iter1 out1)
    (iter, out)

/-- [frazil_large::batch::selectors]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.selectors
  (p : profile.Profile) (rank : Std.Usize) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  let slots :=
    alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) p.terms.slots
  let i ← profile.Profile.turns p
  let out ←
    large_engine.base.Planes.new
      large_engine.base.Q.Insts.Large_engineBaseBaseU32 1#usize i
  let slots1 ←
    batch.selectors_loop0 { start := 0#usize, «end» := p.terms.slots }
      p.terms.n p.terms.f p.terms.slots p.terms.base p.terms.numbers slots
  let s := alloc.vec.Vec.deref slots1
  let a ←
    large_engine.points.Terms.point
      large_engine.base.Q.Insts.Large_engineBaseBaseU32 p.terms rank
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ a ]))
  let «by» ←
    large_engine.points.lagrange
      large_engine.base.Q.Insts.Large_engineBaseBaseU32 s s1
  let i1 ← profile.Profile.turns p
  batch.selectors_loop1 { start := 0#usize, «end» := i1 } out «by»

/-- [frazil_large::batch::{frazil_large::batch::Batch}::step]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Batch.step
  (self : batch.Batch) (reply : Slice Std.U8) (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × batch.Batch)
  := do
  let (r, r1) ← large_engine.run.Run.step self.run self.keys reply fresh
  ok (r, { self with run := r1 })

/-- [frazil_large::batch::{frazil_large::batch::Batch}::made]:
    Source: 'frazil-large/src/batch.rs' -/
def _root_.frazil_large.batch.Batch.made
  (self : batch.Batch) :
  Result (core.result.Result items.Made seed_engine.Abort)
  := do
  if self.order.kits
  then
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        large_engine.program.Wire) self.wires 0#usize
    let r ←
      batch.points large_engine.base.Wide.Insts.Large_engineBaseHeldU64
        self.run w
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          large_engine.program.Wire) self.wires 1#usize
      let r1 ←
        batch.points large_engine.base.Wide.Insts.Large_engineBaseHeldU64
          self.run w1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let w2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            large_engine.program.Wire) self.wires 2#usize
        let r2 ←
          batch.points large_engine.base.Bit.Insts.Large_engineBaseHeldU64
            self.run w2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r3 ← large_engine.run.Run.digest self.run
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            ok (core.result.Result.Ok
              {
                order := self.order,
                seat := self.seat,
                digest := val3,
                items :=
                  (items.Items.Kits
                    { rho := val, cover := val1, bits := val2 })
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              items.Made (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            items.Made (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          items.Made (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        items.Made (core.convert.FromSame seed_engine.Abort) residual
  else
    let b ← items.Order.loads self.order
    if b
    then
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          large_engine.program.Wire) self.wires 0#usize
      let r ←
        batch.points large_engine.base.Small.Insts.Large_engineBaseHeldU32
          self.run w
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let w1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            large_engine.program.Wire) self.wires 1#usize
        let r1 ←
          batch.points large_engine.base.Q.Insts.Large_engineBaseHeldU32
            self.run w1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r2 ← large_engine.run.Run.digest self.run
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            ok (core.result.Result.Ok
              {
                order := self.order,
                seat := self.seat,
                digest := val2,
                items := (items.Items.Load val val1)
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              items.Made (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            items.Made (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          items.Made (core.convert.FromSame seed_engine.Abort) residual
    else
      let fold ← items.Order.fold self.order self.seat.profile
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          large_engine.program.Wire) self.wires 0#usize
      let r ←
        batch.points large_engine.base.Small.Insts.Large_engineBaseHeldU32
          self.run w
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let w1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            large_engine.program.Wire) self.wires 1#usize
        let r1 ←
          batch.points large_engine.base.Small.Insts.Large_engineBaseHeldU32
            self.run w1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let u ←
            if fold > 1#usize
            then batch.unfold val1 self.order.count fold
            else ok val1
          let w2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              large_engine.program.Wire) self.wires 2#usize
          let r2 ←
            batch.points large_engine.base.Q.Insts.Large_engineBaseHeldU32
              self.run w2
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let w3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                large_engine.program.Wire) self.wires 3#usize
            let r3 ←
              batch.points large_engine.base.Bit.Insts.Large_engineBaseHeldU64
                self.run w3
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r4 ← large_engine.run.Run.digest self.run
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                ok (core.result.Result.Ok
                  {
                    order := self.order,
                    seat := self.seat,
                    digest := val4,
                    items :=
                      (items.Items.Nonces
                        { fold, x := val, u, mu := val2, whole := val3 })
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  items.Made (core.convert.FromSame seed_engine.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                items.Made (core.convert.FromSame seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              items.Made (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            items.Made (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          items.Made (core.convert.FromSame seed_engine.Abort) residual

end frazil_large
