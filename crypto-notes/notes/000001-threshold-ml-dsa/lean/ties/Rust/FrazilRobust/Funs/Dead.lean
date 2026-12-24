-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Batch
import Rust.FrazilRobust.Funs.Draw
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::dead::kept]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.kept
  {R : Type} (batchRepliesInst : batch.Replies R) (lift1 : frazil.batch.Lift)
  («from» : R) (k : Std.Usize) :
  Result Std.U64
  := do
  match lift1.kept with
  | none => ok 0#u64
  | some p =>
    let s ← batchRepliesInst.bits «from» p
    let i ← k / 64#usize
    let i1 ← Slice.index_usize s i
    let i2 ← k % 64#usize
    let i3 ← i1 >>> i2
    ok (i3 &&& 1#u64)

/-- [frazil_robust::dead::on_square]: loop body 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.dead.on_square_loop.body
  {R : Type} (batchRepliesInst : batch.Replies R) (weight : Std.U64)
  (square : seed_engine.program.Public) («from» : R)
  (lift1 : frazil.batch.Lift) (iter : core.ops.range.Range Std.Usize)
  (lanes : Slice (Std.U64 × Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Std.U64 ×
    Std.U64))) (Slice (Std.U64 × Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some k =>
    let s ← batchRepliesInst.wide «from» square
    let i ← Slice.index_usize s k
    let i1 ← dead.kept batchRepliesInst lift1 «from» k
    let p ← seed_engine.lifts.line i i1 weight
    let s1 ← Slice.update lanes k p
    ok (cont (iter1, s1))

/-- [frazil_robust::dead::on_square]: loop 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop]
def _root_.frazil_robust.dead.on_square_loop
  {R : Type} (batchRepliesInst : batch.Replies R)
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U64)
  (square : seed_engine.program.Public) («from» : R)
  (lanes : Slice (Std.U64 × Std.U64)) (lift1 : frazil.batch.Lift) :
  Result (Slice (Std.U64 × Std.U64))
  := do
  loop
    (fun (iter1, lanes1) => dead.on_square_loop.body batchRepliesInst weight
      square «from» lift1 iter1 lanes1)
    (iter, lanes)

/-- [frazil_robust::dead::on_square]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.on_square
  {R : Type} (batchRepliesInst : batch.Replies R)
  (p : (frazil.batch.Lift × Std.U64)) (square : seed_engine.program.Public)
  («from» : R) (lanes : Slice (Std.U64 × Std.U64)) :
  Result (Slice (Std.U64 × Std.U64))
  := do
  let (lift1, weight) := p
  let s ← batchRepliesInst.wide «from» square
  let i := Slice.len s
  dead.on_square_loop batchRepliesInst { start := 0#usize, «end» := i } weight
    square «from» lanes lift1

/-- [frazil_robust::dead::line]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.line
  {R : Type} (batchRepliesInst : batch.Replies R) (l : frazil.batch.Kits)
  (i : Std.Usize) («from» : R) :
  Result (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 × Std.U64)))
  := do
  let (lift1, weight) ← batch.weighed l i
  let s ← batchRepliesInst.wide «from» l.shown
  let i1 := Slice.len s
  let lanes ←
    alloc.vec.from_elem (BuiltinClone (Std.U64 × Std.U64)) (weight, 0#u64) i1
  match lift1.square with
  | none => ok (lift1.drawn, lanes)
  | some square =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut lanes)
    let s2 ← dead.on_square batchRepliesInst (lift1, weight) square «from» s1
    let lanes1 := deref_mut_back s2
    ok (lift1.drawn, lanes1)

/-- [frazil_robust::dead::lines]: loop body 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.dead.lines_loop.body
  {R : Type} (batchRepliesInst : batch.Replies R)
  (v : alloc.vec.Vec frazil.batch.Lift) (v1 : alloc.vec.Vec frazil.batch.Lift)
  (w : seed_engine.program.Wire) (p : seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire)
  (v3 : alloc.vec.Vec seed_engine.program.Public) («from» : R)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
  Std.U64)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 × Std.U64)))))
    (alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
    Std.U64)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p1 ←
      dead.line batchRepliesInst
        {
          circle := v,
          low := v1,
          covered := w,
          shown := p,
          verdicts := v2,
          opened := v3
        } i «from»
    let out1 ← alloc.vec.Vec.push out p1
    ok (cont (iter1, out1))

/-- [frazil_robust::dead::lines]: loop 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop]
def _root_.frazil_robust.dead.lines_loop
  {R : Type} (batchRepliesInst : batch.Replies R)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec frazil.batch.Lift)
  (v1 : alloc.vec.Vec frazil.batch.Lift) (w : seed_engine.program.Wire)
  (p : seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire)
  (v3 : alloc.vec.Vec seed_engine.program.Public) («from» : R)
  (out : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
  Std.U64)))) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
    Std.U64))))
  := do
  loop
    (fun (iter1, out1) => dead.lines_loop.body batchRepliesInst v v1 w p v2 v3
      «from» iter1 out1)
    (iter, out)

/-- [frazil_robust::dead::lines]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.lines
  {R : Type} (batchRepliesInst : batch.Replies R) (l : frazil.batch.Kits)
  («from» : R) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
    Std.U64))))
  := do
  let i := alloc.vec.Vec.len l.circle
  let i1 := alloc.vec.Vec.len l.low
  let i2 ← i + i1
  dead.lines_loop batchRepliesInst { start := 0#usize, «end» := i2 } 
    l.circle l.low l.covered l.shown l.verdicts l.opened «from»
    (alloc.vec.Vec.new (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
    Std.U64))))

/-- [frazil_robust::dead::{frazil_robust::dead::Aid}::new]: loop body 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.dead.Aid.new_loop.body
  {R : Type} (batchRepliesInst : batch.Replies R)
  (v : alloc.vec.Vec frazil.batch.Kits) («from» : R)
  (iter : core.ops.range.Range Std.Usize)
  (covered : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 × Std.U64)))))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × (alloc.vec.Vec (seed_engine.program.Wire ×
    (alloc.vec.Vec (Std.U64 × Std.U64))))))) (alloc.vec.Vec
    (seed_engine.program.Wire × (alloc.vec.Vec (seed_engine.program.Wire ×
    (alloc.vec.Vec (Std.U64 × Std.U64)))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done covered)
  | some s =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Kits) v s
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Kits) v s
    let v1 ← dead.lines batchRepliesInst k1 «from»
    let covered1 ← alloc.vec.Vec.push covered (k.covered, v1)
    ok (cont (iter1, covered1))

/-- [frazil_robust::dead::{frazil_robust::dead::Aid}::new]: loop 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop]
def _root_.frazil_robust.dead.Aid.new_loop
  {R : Type} (batchRepliesInst : batch.Replies R)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec frazil.batch.Kits)
  («from» : R)
  (covered : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 × Std.U64)))))) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
    (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 × Std.U64))))))
  := do
  loop
    (fun (iter1, covered1) => dead.Aid.new_loop.body batchRepliesInst v «from»
      iter1 covered1)
    (iter, covered)

/-- [frazil_robust::dead::{frazil_robust::dead::Aid}::new]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.Aid.new
  {R : Type} (batchRepliesInst : batch.Replies R) (layout : batch.Layout)
  (slots : Std.Usize) («from» : R) :
  Result dead.Aid
  := do
  let i := alloc.vec.Vec.len layout.kits
  let covered ←
    dead.Aid.new_loop batchRepliesInst { start := 0#usize, «end» := i }
      layout.kits «from» (alloc.vec.Vec.new (seed_engine.program.Wire ×
      (alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
      Std.U64))))))
  ok { slots, covered }

/-- [frazil_robust::dead::{impl core::default::Default for frazil_robust::dead::Aid}::default]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.Aid.Insts.CoreDefaultDefault.default : Result dead.Aid := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (seed_engine.program.Wire ×
      (alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
      Std.U64)))))
  ok { slots := (core.default.DefaultUsize.default), covered := v }

/-- [frazil_robust::dead::{impl seed_engine::firm::dispute::Held for frazil_robust::dead::Own}::carried_wide]: loop body 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit)) (number : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize) z
    let ok1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.OfKit) v
        number
    let i ← Array.index_usize ok1.scaled c
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← seed_engine.gr.mask frazil.profile.CIRCLE
    let i3 ← lift (i1 &&& i2)
    let a ← Array.update out c i3
    ok (cont (iter1, a))

/-- [frazil_robust::dead::{impl seed_engine::firm::dispute::Held for frazil_robust::dead::Own}::carried_wide]: loop 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop]
def _root_.frazil_robust.dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit)) (number : Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide_loop.body z number
      iter1 out1)
    (iter, out)

/-- [frazil_robust::dead::{impl seed_engine::firm::dispute::Held for frazil_robust::dead::Own}::carried_wide]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide
  (self : dead.Own) (number : Std.Usize) :
  Result (Option (Array Std.U64 8#usize))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize)
      self.kits
  let i := alloc.vec.Vec.len v
  if number >= i
  then ok none
  else
    let out := Array.repeat 8#usize 0#u64
    let out1 ←
      dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide_loop
        { start := 0#usize, «end» := 8#usize } self.kits number out
    ok (some out1)

/-- [frazil_robust::dead::{impl seed_engine::firm::dispute::Held for frazil_robust::dead::Own}::carried]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.Own.Insts.Seed_engineFirmDisputeHeld.carried
  (self : dead.Own) (i : Std.Usize) : Result (Option Std.U32) := do
  ok none

/-- [frazil_robust::dead::read]: loop body 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.dead.read_loop.body
  (lines : Slice (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
  Std.U64)))) (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (term : Std.U64)
  (out : alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32))) (Std.U64 ×
    (alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (term, out))
  | some i =>
    let (w, _) ← Slice.index_usize lines i
    let (_, v) ← Slice.index_usize lines i
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.U64)) v lane
    let i2 ← lift (UScalar.cast .U32 i1)
    let out1 ←
      alloc.vec.Vec.push out (seed_engine.firm.dispute.Read.Lane w lane, i2)
    let (_, v1) ← Slice.index_usize lines i
    let (_, i3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.U64)) v1 lane
    let term1 ← lift (core.num.U64.wrapping_add term i3)
    ok (cont (iter1, term1, out1))

/-- [frazil_robust::dead::read]: loop 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop]
def _root_.frazil_robust.dead.read_loop
  (iter : core.ops.range.Range Std.Usize)
  (lines : Slice (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
  Std.U64)))) (lane : Std.Usize) (term : Std.U64)
  (out : alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)) :
  Result (Std.U64 × (alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)))
  := do
  loop
    (fun (iter1, term1, out1) => dead.read_loop.body lines lane iter1 term1
      out1)
    (iter, term, out)

/-- [frazil_robust::dead::read]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.read
  (lines : Slice (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 ×
  Std.U64)))) (lane : Std.Usize) (term : Std.U64)
  (out : alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)) :
  Result (Std.U64 × (alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)))
  := do
  let i := Slice.len lines
  dead.read_loop { start := 0#usize, «end» := i } lines lane term out

/-- [frazil_robust::dead::{frazil_robust::dead::Aid}::slot]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.Aid.slot
  (self : dead.Aid) (s : Std.Usize)
  (p : (seed_engine.program.Wire × Std.Usize)) (term : Std.U64)
  (out : alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)) :
  Result (Std.U64 × (alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)))
  := do
  let (w, lane) := p
  let (w1, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.program.Wire × (alloc.vec.Vec (seed_engine.program.Wire ×
      (alloc.vec.Vec (Std.U64 × Std.U64)))))) self.covered s
  let b ←
    core.cmp.PartialEq.ne.trait_default
      seed_engine.program.Wire.Insts.CoreCmpPartialEqWire w1 w
  if b
  then ok (term, out)
  else
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × (alloc.vec.Vec (seed_engine.program.Wire ×
        (alloc.vec.Vec (Std.U64 × Std.U64)))))) self.covered s
    let b1 ← alloc.vec.Vec.is_empty Global v
    if b1
    then ok (term, out)
    else
      let (_, v1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (seed_engine.program.Wire × (alloc.vec.Vec (seed_engine.program.Wire
          × (alloc.vec.Vec (Std.U64 × Std.U64)))))) self.covered s
      let s1 := alloc.vec.Vec.deref v1
      let (next, out1) ← dead.read s1 lane term out
      let i ← self.slots * lane
      let i1 ← i + s
      let out2 ←
        alloc.vec.Vec.push out1 (seed_engine.firm.dispute.Read.Carried i1,
          core.num.U32.MAX)
      ok (next, out2)

/-- [frazil_robust::dead::{impl seed_engine::firm::dispute::Outer for frazil_robust::dead::Aid}::reads]: loop body 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads_loop.body
  (i : Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 × Std.U64))))))
  (w : seed_engine.program.Wire) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32))
  (term : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.firm.dispute.Read × Std.U32)) × Std.U64) ((alloc.vec.Vec
    (seed_engine.firm.dispute.Read × Std.U32)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, term))
  | some s =>
    let (term1, out1) ←
      dead.Aid.slot { slots := i, covered := v } s (w, lane) term out
    ok (cont (iter1, out1, term1))

/-- [frazil_robust::dead::{impl seed_engine::firm::dispute::Outer for frazil_robust::dead::Aid}::reads]: loop 0:
    Source: 'frazil-robust/src/dead.rs' -/
@[rust_loop]
def _root_.frazil_robust.dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 × Std.U64))))))
  (w : seed_engine.program.Wire) (lane : Std.Usize)
  (out : alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32))
  (term : Std.U64) :
  Result ((alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)) × Std.U64)
  := do
  loop
    (fun (iter1, out1, term1) =>
      dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads_loop.body i v w lane
      iter1 out1 term1)
    (iter, out, term)

/-- [frazil_robust::dead::{impl seed_engine::firm::dispute::Outer for frazil_robust::dead::Aid}::reads]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads
  (self : dead.Aid) (w : seed_engine.program.Wire) (lane : Std.Usize) :
  Result ((alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)) × Std.U32)
  := do
  let i := alloc.vec.Vec.len self.covered
  let (out, term) ←
    dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads_loop
      { start := 0#usize, «end» := i } self.slots self.covered w lane
      (alloc.vec.Vec.new (seed_engine.firm.dispute.Read × Std.U32)) 0#u64
  let i1 ← lift (UScalar.cast .U32 term)
  ok (out, i1)

/-- [frazil_robust::dead::{impl seed_engine::firm::dispute::Outer for frazil_robust::dead::Own}::reads]:
    Source: 'frazil-robust/src/dead.rs' -/
def _root_.frazil_robust.dead.Own.Insts.Seed_engineFirmDisputeOuter.reads
  (self : dead.Own) (w : seed_engine.program.Wire) (lane : Std.Usize) :
  Result ((alloc.vec.Vec (seed_engine.firm.dispute.Read × Std.U32)) × Std.U32)
  := do
  dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads self.aid w lane

/-- Trait implementation: [frazil_robust::dead::{impl seed_engine::firm::dispute::Outer for frazil_robust::dead::Own}]
    Source: 'frazil-robust/src/dead.rs' -/
@[reducible]
def _root_.frazil_robust.dead.Own.Insts.Seed_engineFirmDisputeOuter : seed_engine.firm.dispute.Outer
  dead.Own := {
  reads := dead.Own.Insts.Seed_engineFirmDisputeOuter.reads
}

/-- Trait implementation: [frazil_robust::dead::{impl seed_engine::firm::dispute::Held for frazil_robust::dead::Own}]
    Source: 'frazil-robust/src/dead.rs' -/
@[reducible]
def _root_.frazil_robust.dead.Own.Insts.Seed_engineFirmDisputeHeld : seed_engine.firm.dispute.Held
  dead.Own := {
  OuterInst := dead.Own.Insts.Seed_engineFirmDisputeOuter
  carried := dead.Own.Insts.Seed_engineFirmDisputeHeld.carried
  carried_wide := dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide
}

/-- Trait implementation: [frazil_robust::dead::{impl seed_engine::firm::dispute::Outer for frazil_robust::dead::Aid}]
    Source: 'frazil-robust/src/dead.rs' -/
@[reducible]
def _root_.frazil_robust.dead.Aid.Insts.Seed_engineFirmDisputeOuter : seed_engine.firm.dispute.Outer
  dead.Aid := {
  reads := dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads
}

/-- Trait implementation: [frazil_robust::dead::{impl core::default::Default for frazil_robust::dead::Aid}]
    Source: 'frazil-robust/src/dead.rs' -/
@[reducible]
def _root_.frazil_robust.dead.Aid.Insts.CoreDefaultDefault : core.default.Default dead.Aid := {
  default := dead.Aid.Insts.CoreDefaultDefault.default
}

end frazil_robust
