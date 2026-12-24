-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeAsks
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeRows
import Rust.SeedEngineDispute.Funs.FirmDisputeWalk
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::walk::start::{impl core::clone::Clone for seed_engine::firm::dispute::walk::start::Blind}::clone]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.Blind.Insts.CoreCloneClone.clone
  (self : firm.dispute.walk.start.Blind) :
  Result firm.dispute.walk.start.Blind
  := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::walk::start::{impl core::clone::Clone for seed_engine::firm::dispute::walk::start::Blind}]
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.start.Blind.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.walk.start.Blind := {
  clone := firm.dispute.walk.start.Blind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::walk::start::{impl core::marker::Copy for seed_engine::firm::dispute::walk::start::Blind}]
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.start.Blind.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.walk.start.Blind := {
  cloneInst := firm.dispute.walk.start.Blind.Insts.CoreCloneClone
}

/-- [seed_engine::firm::dispute::walk::start::tested]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.tested
  (test : program.firm.Test) : Result Std.Usize := do
  let i := alloc.vec.Vec.len test.lasts
  let b ← alloc.vec.Vec.is_empty Global test.rows
  let i1 ← lift (UScalar.cast_fromBool .Usize (¬ b))
  let i2 ← i + i1
  let b1 ← alloc.vec.Vec.is_empty Global test.gap
  let i3 ← lift (UScalar.cast_fromBool .Usize (¬ b1))
  i2 + i3

/-- [seed_engine::firm::dispute::walk::start::add_blind]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.add_blind
  (out : alloc.vec.Vec firm.dispute.walk.start.Blind)
  (cell : Option program.Wire) (p : (Std.Usize × Std.Usize)) (parts : Bool)
  («at» : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec firm.dispute.walk.start.Blind))
  := do
  let (tested, slot) := p
  match cell with
  | none => ok («at», out)
  | some wire1 =>
    let part ← if parts
               then do
                    let i ← «at» + 1#usize
                    ok (some i)
               else ok none
    let out1 ←
      alloc.vec.Vec.push out ({ wire := wire1, tested, slot, «at», part } :
        firm.dispute.walk.start.Blind)
    let i ← «at» + 1#usize
    let i1 ← lift (UScalar.cast_fromBool .Usize parts)
    let at1 ← i + i1
    ok (at1, out1)

/-- [seed_engine::firm::dispute::walk::start::add_blinds]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.add_blinds_loop.body
  (list : Slice (Option program.Wire)) (tested : Std.Usize) (parts : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.dispute.walk.start.Blind) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.dispute.walk.start.Blind) × Std.Usize) (Std.Usize × (alloc.vec.Vec
    firm.dispute.walk.start.Blind)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», out))
  | some slot =>
    let o1 ← Slice.index_usize list slot
    let (at1, out1) ←
      firm.dispute.walk.start.add_blind out o1 (tested, slot) parts «at»
    ok (cont (iter1, out1, at1))

/-- [seed_engine::firm::dispute::walk::start::add_blinds]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.add_blinds_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.dispute.walk.start.Blind)
  (list : Slice (Option program.Wire)) (tested : Std.Usize) (parts : Bool)
  («at» : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec firm.dispute.walk.start.Blind))
  := do
  loop
    (fun (iter1, out1, at1) => firm.dispute.walk.start.add_blinds_loop.body
      list tested parts iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::firm::dispute::walk::start::add_blinds]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.add_blinds
  (out : alloc.vec.Vec firm.dispute.walk.start.Blind)
  (list : Slice (Option program.Wire)) (tested : Std.Usize) (parts : Bool)
  («at» : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec firm.dispute.walk.start.Blind))
  := do
  let i := Slice.len list
  firm.dispute.walk.start.add_blinds_loop { start := 0#usize, «end» := i } out
    list tested parts «at»

/-- [seed_engine::firm::dispute::walk::start::blinds]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.blinds_loop.body
  (v : alloc.vec.Vec program.firm.Last) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.dispute.walk.start.Blind) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.dispute.walk.start.Blind) × Std.Usize) ((alloc.vec.Vec
    firm.dispute.walk.start.Blind) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let i1 ← «at» + 1#usize
    let out1 ←
      alloc.vec.Vec.push out
        ({
           wire := l.blind,
           tested := i,
           slot := l1.slot,
           «at» := i1,
           part := (some «at»)
         } : firm.dispute.walk.start.Blind)
    let at1 ← «at» + 2#usize
    ok (cont (iter1, out1, at1))

/-- [seed_engine::firm::dispute::walk::start::blinds]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.blinds_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.firm.Last)
  (out : alloc.vec.Vec firm.dispute.walk.start.Blind) («at» : Std.Usize) :
  Result ((alloc.vec.Vec firm.dispute.walk.start.Blind) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => firm.dispute.walk.start.blinds_loop.body v iter1
      out1 at1)
    (iter, out, «at»)

/-- [seed_engine::firm::dispute::walk::start::blinds]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.blinds
  (test : program.firm.Test) :
  Result ((alloc.vec.Vec firm.dispute.walk.start.Blind) × Std.Usize)
  := do
  let i ← firm.dispute.walk.start.tested test
  let «at» ← 1#usize + i
  let lasts := alloc.vec.Vec.len test.lasts
  let (out, at1) ←
    firm.dispute.walk.start.blinds_loop { start := 0#usize, «end» := lasts }
      test.lasts (alloc.vec.Vec.new firm.dispute.walk.start.Blind) «at»
  let s := alloc.vec.Vec.deref test.rows
  let b ← alloc.vec.Vec.is_empty Global test.levels
  let (at2, out1) ← firm.dispute.walk.start.add_blinds out s lasts (¬ b) at1
  let s1 := alloc.vec.Vec.deref test.gap
  let b1 ← alloc.vec.Vec.is_empty Global test.rows
  let i1 ← lift (UScalar.cast_fromBool .Usize (¬ b1))
  let i2 ← lasts + i1
  let (at3, out2) ← firm.dispute.walk.start.add_blinds out1 s1 i2 true at2
  ok (out2, at3)

/-- [seed_engine::firm::dispute::walk::start::less_x]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.less_x
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (test : program.firm.Test) (i : Std.Usize)
  (part : T) :
  Result T
  := do
  let i1 := alloc.vec.Vec.len test.lasts
  if i < i1
  then
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) test.lasts i
    let t ← firm.dispute.walk.opened fieldWholeInst v.plan v.store l
    fieldWholeInst.checkBigInst.WholeInst.minus part t
  else ok part

/-- [seed_engine::firm::dispute::walk::start::terms_of]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.terms_of_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (test : program.firm.Test)
  (blinds : Slice firm.dispute.walk.start.Blind) (factors : Slice T)
  (c : Slice (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (terms1 : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms1)
  | some k1 =>
    let b ← Slice.index_usize blinds k1
    match b.part with
    | none => ok (cont (iter1, terms1))
    | some part =>
      let v ← Slice.index_usize c part
      let x ←
        firm.dispute.walk.start.less_x fieldWholeInst
          { plan := p, store := s, rid := a, views := s1, without := i } test
          b.tested v.whole
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) terms1
          b.tested
      let t1 ← Slice.index_usize factors b.slot
      let v1 ← Slice.index_usize c b.at
      let t2 ← fieldWholeInst.checkBigInst.WholeInst.times t1 v1.whole
      let t3 ← fieldWholeInst.checkBigInst.WholeInst.times t2 x
      let t4 ← fieldWholeInst.checkBigInst.WholeInst.plus t t3
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T)
          terms1 b.tested
      let terms2 := index_mut_back t4
      ok (cont (iter1, terms2))

/-- [seed_engine::firm::dispute::walk::start::terms_of]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.terms_of_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (test : program.firm.Test)
  (blinds : Slice firm.dispute.walk.start.Blind) (factors : Slice T)
  (c : Slice (firm.dispute.sums.Value T)) (terms1 : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, terms2) => firm.dispute.walk.start.terms_of_loop.body
      fieldWholeInst p s a s1 i test blinds factors c iter1 terms2)
    (iter, terms1)

/-- [seed_engine::firm::dispute::walk::start::terms_of]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.terms_of
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (test : program.firm.Test)
  (blinds : Slice firm.dispute.walk.start.Blind) (factors : Slice T)
  (c : Slice (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec T)
  := do
  let t ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i ← firm.dispute.walk.start.tested test
  let terms1 ←
    alloc.vec.from_elem
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst t i
  let i1 := Slice.len blinds
  firm.dispute.walk.start.terms_of_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } v.plan v.store v.rid v.views v.without
    test blinds factors c terms1

/-- [seed_engine::firm::dispute::walk::start::sums_to]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.sums_to_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (c : Slice (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (sum : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let v ← Slice.index_usize c k1
    let sum1 ← fieldWholeInst.checkBigInst.WholeInst.plus sum v.whole
    ok (cont (iter1, sum1))

/-- [seed_engine::firm::dispute::walk::start::sums_to]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.sums_to_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (c : Slice (firm.dispute.sums.Value T)) (sum : T) :
  Result T
  := do
  loop
    (fun (iter1, sum1) => firm.dispute.walk.start.sums_to_loop.body
      fieldWholeInst c iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::dispute::walk::start::sums_to]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.sums_to
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (c : Slice (firm.dispute.sums.Value T)) (entry : Slice Std.U8) :
  Result Bool
  := do
  let sum ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i := Slice.len c
  let sum1 ←
    firm.dispute.walk.start.sums_to_loop fieldWholeInst
      { start := 0#usize, «end» := i } c sum
  let o ← fieldWholeInst.take entry
  match o with
  | none => ok false
  | some x =>
    let b ← fieldWholeInst.same x sum1
    if b
    then ok true
    else ok false

/-- [seed_engine::firm::dispute::walk::start::same_terms]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.same_terms_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (terms1 : Slice T)
  (c : Slice (firm.dispute.sums.Value T)) (free : Bool)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let t ← Slice.index_usize terms1 i
    let i1 ← 1#usize + i
    let v ← Slice.index_usize c i1
    let b ← fieldWholeInst.same t v.whole
    ok (cont (iter1, good && ((free && (i = 0#usize)) || b)))

/-- [seed_engine::firm::dispute::walk::start::same_terms]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.same_terms_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (terms1 : Slice T)
  (c : Slice (firm.dispute.sums.Value T)) (good : Bool) (free : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.dispute.walk.start.same_terms_loop.body
      fieldWholeInst terms1 c free iter1 good1)
    (iter, good)

/-- [seed_engine::firm::dispute::walk::start::same_terms]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.same_terms
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (test : program.firm.Test) (terms1 : Slice T)
  (c : Slice (firm.dispute.sums.Value T)) :
  Result Bool
  := do
  let b ← alloc.vec.Vec.is_empty Global test.levels
  let b1 ← alloc.vec.Vec.is_empty Global test.rows
  let i := Slice.len terms1
  firm.dispute.walk.start.same_terms_loop fieldWholeInst
    { start := 0#usize, «end» := i } terms1 c true (b && (¬ b1))

/-- [seed_engine::firm::dispute::walk::start::first_open]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.first_open_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (tested : Std.Usize) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tested)
  | some i =>
    let i1 ← 1#usize + i
    let v ← firm.dispute.walk.column fieldWholeInst claims i1
    let s := alloc.vec.Vec.deref v
    let t ← firm.dispute.walk.total fieldWholeInst s
    let b ← fieldWholeInst.is_zero t
    if b
    then ok (cont iter1)
    else ok (done i)

/-- [seed_engine::firm::dispute::walk::start::first_open]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.first_open_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (tested : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun iter1 => firm.dispute.walk.start.first_open_loop.body fieldWholeInst
      claims tested iter1)
    iter

/-- [seed_engine::firm::dispute::walk::start::first_open]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.start.first_open
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (tested : Std.Usize) :
  Result Std.Usize
  := do
  firm.dispute.walk.start.first_open_loop fieldWholeInst
    { start := 0#usize, «end» := tested } claims tested

/-- [seed_engine::firm::dispute::walk::start::words]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.words_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize claims j
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v1.whole ] : Array T
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let d ← fieldWholeInst.checkBigInst.WholeInst.wrap ret
    let out1 ← alloc.vec.Vec.push out d
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::start::words]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.words_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.start.words_loop.body
      fieldWholeInst claims iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::start::words]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.words
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (alloc.vec.Vec store.Data)
  := do
  let i := Slice.len claims
  firm.dispute.walk.start.words_loop fieldWholeInst
    { start := 0#usize, «end» := i } claims (alloc.vec.Vec.new store.Data)

/-- [seed_engine::firm::dispute::walk::start::lefts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.lefts_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (test : program.firm.Test) (blinds : Slice firm.dispute.walk.start.Blind)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec T))) (alloc.vec.Vec (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let b ← Slice.index_usize blinds k1
    let b1 ← Slice.index_usize blinds k1
    let i := alloc.vec.Vec.len test.lasts
    match b.part with
    | none => ok (cont (iter1, out))
    | some part =>
      if b1.tested < i
      then
        let v ← firm.dispute.walk.column fieldWholeInst claims part
        let out1 ← alloc.vec.Vec.push out v
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::walk::start::lefts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.lefts_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (test : program.firm.Test)
  (blinds : Slice firm.dispute.walk.start.Blind)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (out : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (alloc.vec.Vec (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.start.lefts_loop.body
      fieldWholeInst test blinds claims iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::start::lefts]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.lefts
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (test : program.firm.Test) (blinds : Slice firm.dispute.walk.start.Blind)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (alloc.vec.Vec (alloc.vec.Vec T))
  := do
  let i := Slice.len blinds
  firm.dispute.walk.start.lefts_loop fieldWholeInst
    { start := 0#usize, «end» := i } test blinds claims (alloc.vec.Vec.new
    (alloc.vec.Vec T))

/-- [seed_engine::firm::dispute::walk::start::by_slot]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.by_slot_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (blinds : Slice firm.dispute.walk.start.Blind)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (tested : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec T))) (alloc.vec.Vec (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let b ← Slice.index_usize blinds k1
    let b1 ← Slice.index_usize blinds k1
    match b.part with
    | none => ok (cont (iter1, out))
    | some part =>
      if b1.tested = tested
      then
        let v ← firm.dispute.walk.column fieldWholeInst claims part
        let b2 ← Slice.index_usize blinds k1
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec T)) out b2.slot
        let out1 := index_mut_back v
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::walk::start::by_slot]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.by_slot_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (blinds : Slice firm.dispute.walk.start.Blind)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (tested : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (alloc.vec.Vec (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.start.by_slot_loop.body
      fieldWholeInst blinds claims tested iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::start::by_slot]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.by_slot
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (slots : Std.Usize)
  (blinds : Slice firm.dispute.walk.start.Blind)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (tested : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec T))
  := do
  let t ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i := Slice.len claims
  let v ←
    alloc.vec.from_elem
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst t i
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst) v
      slots
  let i1 := Slice.len blinds
  firm.dispute.walk.start.by_slot_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } blinds claims tested out

/-- [seed_engine::firm::dispute::walk::start::with_blinds]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.with_blinds_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (blinds : Slice firm.dispute.walk.start.Blind) (tested : Std.Usize)
  (factors : Slice T) (c : Slice (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) («with» : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «with»)
  | some k1 =>
    let b ← Slice.index_usize blinds k1
    if b.tested = tested
    then
      let t ← Slice.index_usize factors b.slot
      let v ← Slice.index_usize c b.at
      let t1 ← fieldWholeInst.checkBigInst.WholeInst.times t v.whole
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T)
          «with» b.slot
      let with1 := index_mut_back t1
      ok (cont (iter1, with1))
    else ok (cont (iter1, «with»))

/-- [seed_engine::firm::dispute::walk::start::with_blinds]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.with_blinds_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (blinds : Slice firm.dispute.walk.start.Blind) (tested : Std.Usize)
  (factors : Slice T) (c : Slice (firm.dispute.sums.Value T))
  («with» : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, with1) => firm.dispute.walk.start.with_blinds_loop.body
      fieldWholeInst blinds tested factors c iter1 with1)
    (iter, «with»)

/-- [seed_engine::firm::dispute::walk::start::with_blinds]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.with_blinds
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (blinds : Slice firm.dispute.walk.start.Blind) (tested : Std.Usize)
  (factors : Slice T) (c : Slice (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec T)
  := do
  let t ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i := Slice.len factors
  let «with» ←
    alloc.vec.from_elem
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst t i
  let i1 := Slice.len blinds
  firm.dispute.walk.start.with_blinds_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } blinds tested factors c «with»

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::false_starts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.Walk.false_starts_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (alloc.vec.Vec T))
  (plan : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (s2 : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (test : program.firm.Test) (blinds : Slice firm.dispute.walk.start.Blind)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (round : Std.Usize) («from» : Std.Usize) (tail : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let v2 ← Slice.index_usize s2 round
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v2 j
    let i1 := alloc.vec.Vec.len v3
    let i2 ← i1 - tail
    let first ← i2 + «from»
    let v4 ← Slice.index_usize s2 round
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v4 j
    let r ← fieldWholeInst.RING
    let i3 ← program.Ring.bytes r 1#usize
    let i4 ← first + i3
    let entry ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v5 { start := first, «end» := i4 }
    let v6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        T)) v1 j
    let s3 := alloc.vec.Vec.deref v6
    let v7 ← Slice.index_usize claims j
    let s4 := alloc.vec.Vec.deref v7
    let terms1 ←
      firm.dispute.walk.start.terms_of fieldWholeInst
        { plan, store := s, rid := a, views := s1, without := i } test blinds
        s3 s4
    let v8 ← Slice.index_usize claims j
    let i5 := alloc.vec.Vec.len terms1
    let i6 ← 1#usize + i5
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        (firm.dispute.sums.Value T)) v8 { «end» := i6 }
    let b ← firm.dispute.walk.start.sums_to fieldWholeInst s5 entry
    let s6 := alloc.vec.Vec.deref terms1
    let v9 ← Slice.index_usize claims j
    let s7 := alloc.vec.Vec.deref v9
    let b1 ← firm.dispute.walk.start.same_terms fieldWholeInst test s6 s7
    let i7 ← lift (UScalar.cast_fromBool .U32 (¬ (b && b1)))
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i9 ← i7 <<< i8
    let bad1 ← lift (bad ||| i9)
    ok (cont (iter1, bad1))

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::false_starts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.Walk.false_starts_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec T)) (plan : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (s2 : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (test : program.firm.Test) (blinds : Slice firm.dispute.walk.start.Blind)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (round : Std.Usize) (bad : Std.U32) («from» : Std.Usize) (tail : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => firm.dispute.walk.start.Walk.false_starts_loop.body
      fieldWholeInst v v1 plan s a s1 i s2 test blinds claims round «from» tail
      iter1 bad1)
    (iter, bad)

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::false_starts]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.Walk.false_starts
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (d : firm.dispute.walk.Desk)
  (test : program.firm.Test) (blinds : Slice firm.dispute.walk.start.Blind)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result Std.U32
  := do
  let round ← program.Plan.impl.rounds d.v.plan
  let v ← program.firm.Plan.rings_of d.v.plan 0#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      program.Ring) v { «end» := self.ask.test }
  let «from» ← program.Ring.elements s
  let (tail, _) ← program.firm.Plan.tails d.v.plan round
  let i := Slice.len claims
  firm.dispute.walk.start.Walk.false_starts_loop fieldWholeInst
    { start := 0#usize, «end» := i } self.all self.factors d.v.plan d.v.store
    d.v.rid d.v.views d.v.without d.log test blinds claims round 0#u32 «from»
    tail

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_blind]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.Walk.unfit_blind_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T)
  (blinds : Slice firm.dispute.walk.start.Blind) (tested : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option
    firm.dispute.walk.start.Blind))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k1 =>
    let b ← Slice.index_usize blinds k1
    if b.tested = tested
    then
      let b1 ← Slice.index_usize blinds k1
      let v ← firm.dispute.walk.column fieldWholeInst claims b1.at
      let s := alloc.vec.Vec.deref v
      let b2 ← firm.dispute.field.Curve.fits fieldWholeInst self.curve s
      if b2
      then ok (cont iter1)
      else let b3 ← Slice.index_usize blinds k1
           ok (done (some b3))
    else ok (cont iter1)

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_blind]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.Walk.unfit_blind_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (blinds : Slice firm.dispute.walk.start.Blind) (tested : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Option firm.dispute.walk.start.Blind)
  := do
  loop
    (fun iter1 => firm.dispute.walk.start.Walk.unfit_blind_loop.body
      fieldWholeInst self blinds tested claims iter1)
    iter

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_blind]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.Walk.unfit_blind
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T)
  (blinds : Slice firm.dispute.walk.start.Blind) (tested : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Option firm.dispute.walk.start.Blind)
  := do
  let i := Slice.len blinds
  firm.dispute.walk.start.Walk.unfit_blind_loop fieldWholeInst
    { start := 0#usize, «end» := i } self blinds tested claims

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::blind]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.start.Walk.blind_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (blinds : Slice firm.dispute.walk.start.Blind) (tested : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.walk.Walk T)) (firm.dispute.walk.Walk T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        T)) self.factors j
    let s := alloc.vec.Vec.deref v
    let v1 ← Slice.index_usize claims j
    let s1 := alloc.vec.Vec.deref v1
    let v2 ←
      firm.dispute.walk.start.with_blinds fieldWholeInst blinds tested s s1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec T)) self.factors j
    let v3 := index_mut_back v2
    ok (cont (iter1, { self with factors := v3 }))

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::blind]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.start.Walk.blind_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (blinds : Slice firm.dispute.walk.start.Blind) (tested : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (firm.dispute.walk.Walk T)
  := do
  loop
    (fun (iter1, self1) => firm.dispute.walk.start.Walk.blind_loop.body
      fieldWholeInst blinds tested claims iter1 self1)
    (iter, self)

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::blind]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.Walk.blind
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T)
  (blinds : Slice firm.dispute.walk.start.Blind) (tested : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (firm.dispute.walk.Walk T)
  := do
  let i := Slice.len claims
  firm.dispute.walk.start.Walk.blind_loop fieldWholeInst
    { start := 0#usize, «end» := i } self blinds tested claims

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::after_start]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.Walk.after_start
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (test : program.firm.Test)
  (slots : Std.Usize) (blinds : Slice firm.dispute.walk.start.Blind)
  (chosen : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  let tested ← firm.dispute.walk.start.tested test
  if chosen = tested
  then ok (firm.dispute.walk.STUCK, self)
  else
    let b ← alloc.vec.Vec.is_empty Global test.gap
    let i ← tested - 1#usize
    if (¬ b) && (chosen = i)
    then
      let parts ←
        firm.dispute.walk.start.by_slot fieldWholeInst slots blinds claims
          chosen
      let i1 ← firm.dispute.walk.Walk.everyone fieldWholeInst self
      let a := Array.repeat 5#usize 0#usize
      firm.dispute.walk.Walk.put fieldWholeInst self i1 firm.dispute.asks.TIES
        a (firm.dispute.walk.Wait.Ties parts)
    else
      let b1 ← alloc.vec.Vec.is_empty Global test.levels
      if b1
      then
        let self1 ←
          firm.dispute.walk.start.Walk.blind fieldWholeInst self blinds chosen
            claims
        let i1 ← firm.dispute.rows.Rows.len fieldWholeInst self1.public.rows
        let i2 ← 1#usize + chosen
        let v ← firm.dispute.walk.column fieldWholeInst claims i2
        firm.dispute.walk.Walk.rows fieldWholeInst self1 0#usize i1 v
      else
        let left ←
          firm.dispute.walk.start.lefts fieldWholeInst test blinds claims
        let i1 := alloc.vec.Vec.len test.lasts
        let parts ←
          firm.dispute.walk.start.by_slot fieldWholeInst slots blinds claims i1
        let i2 ← firm.dispute.walk.Walk.everyone fieldWholeInst self
        let a := Array.repeat 5#usize 0#usize
        firm.dispute.walk.Walk.put fieldWholeInst self i2
          firm.dispute.asks.LEVELS a (firm.dispute.walk.Wait.Levels left parts)

/-- [seed_engine::firm::dispute::walk::start::{seed_engine::firm::dispute::walk::Walk<T>}::start]:
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
def _root_.seed_engine.firm.dispute.walk.start.Walk.start
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (d : firm.dispute.walk.Desk) (cache : firm.dispute.sums.Cache) (outer : O)
  (test : program.firm.Test) (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  :
  Result ((core.result.Result firm.dispute.Next firm.dispute.Next) ×
    (firm.dispute.walk.Walk T) × firm.dispute.sums.Cache)
  := do
  let p ← firm.dispute.walk.start.blinds test
  let tested ← firm.dispute.walk.start.tested test
  let (blinds, count) := p
  let r ← fieldWholeInst.RING
  let b ← firm.dispute.field.Base.of d.v.plan.terms r
  let v ← alloc.vec.from_elem core.clone.CloneBool true count
  let s := alloc.vec.Vec.deref v
  let r1 ← firm.dispute.walk.Walk.read fieldWholeInst self b answers s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref blinds
    let s2 := alloc.vec.Vec.deref val
    let i ←
      firm.dispute.walk.start.Walk.false_starts fieldWholeInst self d test s1
        s2
    let r2 ← firm.dispute.walk.named i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s3 := alloc.vec.Vec.deref val
      let v1 ← firm.dispute.walk.column fieldWholeInst s3 0#usize
      let s4 := alloc.vec.Vec.deref v1
      let t ← firm.dispute.walk.total fieldWholeInst s4
      let b1 ← fieldWholeInst.is_zero t
      if b1
      then
        let s5 := alloc.vec.Vec.deref val
        let chosen ←
          firm.dispute.walk.start.first_open fieldWholeInst s5 tested
        let s6 := alloc.vec.Vec.deref blinds
        let s7 := alloc.vec.Vec.deref val
        let o ←
          firm.dispute.walk.start.Walk.unfit_blind fieldWholeInst self s6
            chosen s7
        match o with
        | none =>
          let s8 := alloc.vec.Vec.deref blinds
          let s9 := alloc.vec.Vec.deref val
          let (n, self1) ←
            firm.dispute.walk.start.Walk.after_start fieldWholeInst self test
              d.v.plan.terms.slots s8 chosen s9
          ok (core.result.Result.Ok n, self1, cache)
        | some b2 =>
          let s8 := alloc.vec.Vec.deref val
          let (n, self1, cache1) ←
            firm.dispute.walk.Walk.descend fieldWholeInst OuterInst self 
              d.v cache outer (firm.dispute.Read.Lane b2.wire 0#usize) (s8,
              b2.at)
          ok (core.result.Result.Ok n, self1, cache1)
      else
        let r3 ← fieldWholeInst.RING
        let s5 := alloc.vec.Vec.deref val
        let v2 ← firm.dispute.walk.start.words fieldWholeInst s5
        let (n, self1) ←
          firm.dispute.walk.Walk.accounts fieldWholeInst self
            (firm.dispute.Basic.Word r3) v2
        ok (core.result.Result.Ok n, self1, cache)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
      ok (r3, self, cache)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
    ok (r2, self, cache)

end seed_engine
