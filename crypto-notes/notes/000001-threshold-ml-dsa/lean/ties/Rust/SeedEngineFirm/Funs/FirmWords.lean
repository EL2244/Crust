-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
import Rust.SeedEngineFirm.Funs.FirmSweep
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.SwapRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- Trait implementation: [seed_engine::firm::words::{impl core::clone::Clone for seed_engine::firm::words::Ask}]
    Source: 'seed-engine/src/firm/words.rs' -/
@[reducible]
def _root_.seed_engine.firm.words.Ask.Insts.CoreCloneClone : core.clone.Clone firm.words.Ask := {
  clone := firm.words.Ask.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::words::{impl core::marker::Copy for seed_engine::firm::words::Ask}]
    Source: 'seed-engine/src/firm/words.rs' -/
@[reducible]
def _root_.seed_engine.firm.words.Ask.Insts.CoreMarkerCopy : core.marker.Copy firm.words.Ask := {
  cloneInst := firm.words.Ask.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::words::{impl core::marker::StructuralPartialEq for seed_engine::firm::words::Ask}]
    Source: 'seed-engine/src/firm/words.rs' -/
@[reducible]
def _root_.seed_engine.firm.words.Ask.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.words.Ask := {
}

/-- Trait implementation: [seed_engine::firm::words::{impl core::cmp::PartialEq<seed_engine::firm::words::Ask> for seed_engine::firm::words::Ask}]
    Source: 'seed-engine/src/firm/words.rs' -/
@[reducible]
impl_def firm.words.Ask.Insts.CoreCmpPartialEqAsk : core.cmp.PartialEq
  firm.words.Ask firm.words.Ask := {
  eq := firm.words.Ask.Insts.CoreCmpPartialEqAsk.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.words.Ask.Insts.CoreCmpPartialEqAsk
}

/-- [seed_engine::firm::words::{impl core::cmp::Eq for seed_engine::firm::words::Ask}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.Ask.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.words.Ask) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::words::{impl core::cmp::Eq for seed_engine::firm::words::Ask}]
    Source: 'seed-engine/src/firm/words.rs' -/
@[reducible]
def _root_.seed_engine.firm.words.Ask.Insts.CoreCmpEq : core.cmp.Eq firm.words.Ask := {
  partialEqInst := firm.words.Ask.Insts.CoreCmpPartialEqAsk
  assert_fields_are_eq := firm.words.Ask.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::words::RINGS]
    Source: 'seed-engine/src/firm/words.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.words.RINGS : Array program.Ring 4#usize :=
  Array.make 4#usize [
    program.Ring.Bit, program.Ring.Residue, program.Ring.Short, program.Ring.Z
    32#usize
    ]

/-- [seed_engine::firm::words::label]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.label
  (name1 : Array Std.U8 64#usize) (round : Std.Usize)
  (view : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice name1)
  let i ← lift (UScalar.cast .U16 round)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice view)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  hash.digest (Rust.toStr "seed-engine/firm-word-name") s3

/-- [seed_engine::firm::words::scale]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.scale_loop.body
  (t : keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (of : Std.Usize) (e : small.Small) (iter : core.ops.range.Range Std.Usize)
  (out : firm.sweep.Units) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Units)
    firm.sweep.Units)
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some s =>
    let u ← firm.sweep.Units.holder of
    let u1 ←
      firm.sweep.Units.slot
        {
          terms := t,
          me := i,
          «name» := a,
          pairs := v,
          sets := v1,
          seeds := v2,
          crews := v3,
          covers := v4,
          tag := t1,
          origin := o,
          salt := a1,
          «seal» := o1
        } s
    let u2 ← firm.sweep.Units.minus u u1
    let out1 ← firm.sweep.Units.times out e u2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::words::scale]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.scale_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (of : Std.Usize) (e : small.Small)
  (out : firm.sweep.Units) :
  Result firm.sweep.Units
  := do
  loop
    (fun (iter1, out1) => firm.words.scale_loop.body t i a v v1 v2 v3 v4 t1 o
      a1 o1 of e iter1 out1)
    (iter, out)

/-- [seed_engine::firm::words::scale]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.scale
  (keys1 : keys.Keys) (of : Std.Usize) (slots : (Std.Usize × Std.Usize)) :
  Result firm.sweep.Units
  := do
  let e ← keys.Terms.small keys1.terms
  let (i, i1) := slots
  let i2 ← i + i1
  firm.words.scale_loop { start := i, «end» := i2 } keys1.terms keys1.me
    keys1.name keys1.pairs keys1.sets keys1.seeds keys1.crews keys1.covers
    keys1.tag keys1.origin keys1.salt keys1.seal of e firm.sweep.Units.ONE

/-- [seed_engine::firm::words::word]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.word
  (keys1 : keys.Keys) (drawn : Slice firm.sweep.Drawn)
  (first : Array Std.Usize 4#usize) (p : (Std.Usize × Std.Usize))
  (ask : firm.words.Ask) («at» : Std.Usize) :
  Result store.Data
  := do
  let (k1, of) := p
  let i := read_discriminant ask.class
  let «class» ← lift (IScalar.hcast .Usize i)
  let scale ← firm.words.scale keys1 of ask.slots
  let i1 ← Array.index_usize first «class»
  let i2 ← i1 + k1
  let d ← Slice.index_usize drawn i2
  let s ← keys.Terms.small keys1.terms
  let r ← Array.index_usize firm.words.RINGS «class»
  firm.sweep.Drawn.take d s (r, ask.count, true) «at» (some scale)

/-- [seed_engine::firm::words::{seed_engine::firm::words::Swept}::of]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.Swept.of_loop.body
  (self : firm.words.Swept) (keys1 : keys.Keys) (k1 : Std.Usize)
  (of : Std.Usize) (asks : Slice firm.words.Ask) (wanted : Slice Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize wanted i
    if b
    then
      let a ← Slice.index_usize asks i
      if a.count > 0#usize
      then
        let s := alloc.vec.Vec.deref self.drawn
        let a1 ← Slice.index_usize asks i
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            self.at i
        let d ← firm.words.word keys1 s self.first (k1, of) a1 i1
        let out1 ← alloc.vec.Vec.push out d
        ok (cont (iter1, out1))
      else
        let out1 ← alloc.vec.Vec.push out store.Data.None
        ok (cont (iter1, out1))
    else
      let out1 ← alloc.vec.Vec.push out store.Data.None
      ok (cont (iter1, out1))

/-- [seed_engine::firm::words::{seed_engine::firm::words::Swept}::of]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.Swept.of_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.words.Swept)
  (keys1 : keys.Keys) (k1 : Std.Usize) (of : Std.Usize)
  (asks : Slice firm.words.Ask) (wanted : Slice Bool)
  (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => firm.words.Swept.of_loop.body self keys1 k1 of asks
      wanted iter1 out1)
    (iter, out)

/-- [seed_engine::firm::words::{seed_engine::firm::words::Swept}::of]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.Swept.of
  (self : firm.words.Swept) (keys1 : keys.Keys) (p : (Std.Usize × Std.Usize))
  (asks : Slice firm.words.Ask) (wanted : Slice Bool) :
  Result (alloc.vec.Vec store.Data)
  := do
  let (k1, of) := p
  let i := Slice.len asks
  let out := alloc.vec.Vec.with_capacity store.Data i
  let i1 := Slice.len asks
  firm.words.Swept.of_loop { start := 0#usize, «end» := i1 } self keys1 k1 of
    asks wanted out

/-- [seed_engine::firm::words::{seed_engine::firm::words::Swept}::all]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.Swept.all_loop.body
  (self : firm.words.Swept) (keys1 : keys.Keys) (all : Slice Std.Usize)
  (asks : Slice firm.words.Ask) (wanted : Slice Bool)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec store.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec store.Data))) (alloc.vec.Vec (alloc.vec.Vec store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ← Slice.index_usize all k1
    let v ← firm.words.Swept.of self keys1 (k1, i) asks wanted
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [seed_engine::firm::words::{seed_engine::firm::words::Swept}::all]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.Swept.all_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.words.Swept)
  (keys1 : keys.Keys) (all : Slice Std.Usize) (asks : Slice firm.words.Ask)
  (wanted : Slice Bool) (out : alloc.vec.Vec (alloc.vec.Vec store.Data)) :
  Result (alloc.vec.Vec (alloc.vec.Vec store.Data))
  := do
  loop
    (fun (iter1, out1) => firm.words.Swept.all_loop.body self keys1 all asks
      wanted iter1 out1)
    (iter, out)

/-- [seed_engine::firm::words::{seed_engine::firm::words::Swept}::all]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.Swept.all
  (self : firm.words.Swept) (keys1 : keys.Keys) (all : Slice Std.Usize)
  (asks : Slice firm.words.Ask) (wanted : Slice Bool) :
  Result (alloc.vec.Vec (alloc.vec.Vec store.Data))
  := do
  let i := Slice.len all
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec store.Data) i
  let i1 := Slice.len all
  firm.words.Swept.all_loop { start := 0#usize, «end» := i1 } self keys1 all
    asks wanted out

/-- [seed_engine::firm::words::jobs_of]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.jobs_of_loop.body
  («class» : Std.Usize) (lens : Slice Std.Usize) (all : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (jobs : alloc.vec.Vec firm.sweep.Job)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Job)) (alloc.vec.Vec firm.sweep.Job))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done jobs)
  | some table =>
    let i ← Slice.index_usize all table
    let i1 ← Slice.index_usize all table
    let step ← firm.sweep.Units.holder i1
    let r ← Array.index_usize firm.words.RINGS «class»
    let (_, i2) ← firm.sweep.class r
    let i3 ← i2 * «class»
    let i4 ← firm.sweep.RANGE
    let «at» ← i3 * i4
    let lens1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize lens
    let jobs1 ←
      alloc.vec.Vec.push jobs
        ({
           «class»,
           family := (program.Family.Known i 0#u32),
           table,
           «at»,
           lens := lens1,
           step,
           own := false
         } : firm.sweep.Job)
    ok (cont (iter1, jobs1))

/-- [seed_engine::firm::words::jobs_of]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.jobs_of_loop
  (iter : core.ops.range.Range Std.Usize) («class» : Std.Usize)
  (lens : Slice Std.Usize) (all : Slice Std.Usize)
  (jobs : alloc.vec.Vec firm.sweep.Job) :
  Result (alloc.vec.Vec firm.sweep.Job)
  := do
  loop
    (fun (iter1, jobs1) => firm.words.jobs_of_loop.body «class» lens all iter1
      jobs1)
    (iter, jobs)

/-- [seed_engine::firm::words::jobs_of]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.jobs_of
  («class» : Std.Usize) (lens : Slice Std.Usize) (all : Slice Std.Usize)
  (jobs : alloc.vec.Vec firm.sweep.Job) :
  Result (alloc.vec.Vec firm.sweep.Job)
  := do
  let i := Slice.len all
  firm.words.jobs_of_loop { start := 0#usize, «end» := i } «class» lens all
    jobs

/-- [seed_engine::firm::words::trim]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.trim_loop.body
  (lens : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let i := alloc.vec.Vec.len lens
  let i1 ← i - 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) lens
      i1
  if i2 = 0#usize
  then let (_, lens1) ← alloc.vec.Vec.pop Global lens
       ok (cont lens1)
  else ok (done lens)

/-- [seed_engine::firm::words::trim]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.trim_loop
  (lens : alloc.vec.Vec Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  loop
    (fun lens1 => firm.words.trim_loop.body lens1)
    lens

/-- [seed_engine::firm::words::trim]:
    Source: 'seed-engine/src/firm/words.rs' -/
@[reducible]
def _root_.seed_engine.firm.words.trim
  (lens : alloc.vec.Vec Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  firm.words.trim_loop lens

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::jobs]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.Rows.jobs_loop.body
  (all : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : firm.words.Rows) (jobs : alloc.vec.Vec firm.sweep.Job)
  (first : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.words.Rows ×
    (alloc.vec.Vec firm.sweep.Job) × (Array Std.Usize 4#usize))
    (firm.words.Rows × (alloc.vec.Vec firm.sweep.Job) × (Array Std.Usize
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, jobs, first))
  | some «class» =>
    let i := alloc.vec.Vec.len jobs
    let (_, index_mut_back) ← Array.index_mut_usize first «class»
    let b ← Array.index_usize self.used «class»
    if b
    then
      let (v, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.lens «class»
      let v1 ← firm.words.trim v
      let v2 := index_mut_back1 v1
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) v2 «class»
      let s := alloc.vec.Vec.deref v3
      let jobs1 ← firm.words.jobs_of «class» s all jobs
      let a := index_mut_back i
      ok (cont (iter1, { self with lens := v2 }, jobs1, a))
    else let a := index_mut_back i
         ok (cont (iter1, self, jobs, a))

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::jobs]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.Rows.jobs_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.words.Rows)
  (all : Slice Std.Usize) (jobs : alloc.vec.Vec firm.sweep.Job)
  (first : Array Std.Usize 4#usize) :
  Result (firm.words.Rows × (alloc.vec.Vec firm.sweep.Job) × (Array Std.Usize
    4#usize))
  := do
  loop
    (fun (iter1, self1, jobs1, first1) => firm.words.Rows.jobs_loop.body all
      iter1 self1 jobs1 first1)
    (iter, self, jobs, first)

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::jobs]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.Rows.jobs
  (self : firm.words.Rows) (all : Slice Std.Usize) :
  Result (((alloc.vec.Vec firm.sweep.Job) × (Array Std.Usize 4#usize)) ×
    firm.words.Rows)
  := do
  let first := Array.repeat 4#usize 0#usize
  let (self1, jobs, first1) ←
    firm.words.Rows.jobs_loop { start := 0#usize, «end» := 4#usize } self all
      (alloc.vec.Vec.new firm.sweep.Job) first
  ok ((jobs, first1), self1)

/-- [seed_engine::firm::words::lengthen]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.lengthen_loop.body
  («by» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lens : Slice Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize))
    (Slice Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lens)
  | some x =>
    let i ← Slice.index_usize lens x
    let i1 ← i + «by»
    let s ← Slice.update lens x i1
    ok (cont (iter1, s))

/-- [seed_engine::firm::words::lengthen]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.lengthen_loop
  (iter : core.ops.range.Range Std.Usize) (lens : Slice Std.Usize)
  («by» : Std.Usize) :
  Result (Slice Std.Usize)
  := do
  loop
    (fun (iter1, lens1) => firm.words.lengthen_loop.body «by» iter1 lens1)
    (iter, lens)

/-- [seed_engine::firm::words::lengthen]:
    Source: 'seed-engine/src/firm/words.rs' -/
@[reducible]
def _root_.seed_engine.firm.words.lengthen
  (lens : Slice Std.Usize) (rows : Std.Usize) («by» : Std.Usize) :
  Result (Slice Std.Usize)
  := do
  firm.words.lengthen_loop { start := 0#usize, «end» := rows } lens «by»

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::take]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.Rows.take
  (self : firm.words.Rows) (e : small.Small) (i : Std.Usize)
  (ask : firm.words.Ask) (wanted : Bool) (rows : Std.Usize) :
  Result firm.words.Rows
  := do
  let i1 := read_discriminant ask.class
  let «class» ← lift (IScalar.hcast .Usize i1)
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.lens «class»
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
      0#usize
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.at i
  let (v1, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.Usize)) self.lens «class»
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let r ← Array.index_usize firm.words.RINGS «class»
  let i3 ← firm.sweep.row e r ask.count true
  let s1 ← firm.words.lengthen s rows i3
  let (v2, v3, b) ←
    if wanted
    then
      let v4 := deref_mut_back s1
      let v5 := index_mut_back1 v4
      let v6 := index_mut_back i2
      ok (v5, v6, decide (ask.count > 0#usize))
    else
      let v4 := deref_mut_back s1
      let v5 := index_mut_back1 v4
      let v6 := index_mut_back i2
      ok (v5, v6, false)
  let b1 ← Array.index_usize self.used «class»
  let a ← Array.update self.used «class» (b1 || b)
  ok { lens := v2, «at» := v3, used := a }

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::span]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.Rows.span_loop.body
  (e : small.Small) (asks : Slice firm.words.Ask) (wanted : Slice Bool)
  (size : Std.Usize) (span : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : firm.words.Rows) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.words.Rows)
    firm.words.Rows)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let a ← Slice.index_usize asks i
    let (_, i1) := a.slots
    if i1 = span
    then
      let a1 ← Slice.index_usize asks i
      let b ← Slice.index_usize wanted i
      let i2 ← size - span
      let self1 ← firm.words.Rows.take self e i a1 b i2
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::span]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.Rows.span_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.words.Rows)
  (e : small.Small) (asks : Slice firm.words.Ask) (wanted : Slice Bool)
  (size : Std.Usize) (span : Std.Usize) :
  Result firm.words.Rows
  := do
  loop
    (fun (iter1, self1) => firm.words.Rows.span_loop.body e asks wanted size
      span iter1 self1)
    (iter, self)

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::span]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.Rows.span
  (self : firm.words.Rows) (e : small.Small) (asks : Slice firm.words.Ask)
  (wanted : Slice Bool) (size : Std.Usize) (span : Std.Usize) :
  Result firm.words.Rows
  := do
  let i := Slice.len asks
  firm.words.Rows.span_loop { start := 0#usize, «end» := i } self e asks wanted
    size span

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::new]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.Rows.new_loop.body
  (e : small.Small) (size : Std.Usize) (asks : Slice firm.words.Ask)
  (wanted : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (out : firm.words.Rows) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.words.Rows)
    firm.words.Rows)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some span =>
    let out1 ← firm.words.Rows.span out e asks wanted size span
    ok (cont (iter1, out1))

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::new]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.Rows.new_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small) (size : Std.Usize)
  (asks : Slice firm.words.Ask) (wanted : Slice Bool) (out : firm.words.Rows) :
  Result firm.words.Rows
  := do
  loop
    (fun (iter1, out1) => firm.words.Rows.new_loop.body e size asks wanted
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::words::{seed_engine::firm::words::Rows}::new]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.Rows.new
  (e : small.Small) (f : Std.Usize) (size : Std.Usize)
  (asks : Slice firm.words.Ask) (wanted : Slice Bool) :
  Result firm.words.Rows
  := do
  let i ← size - 1#usize
  let v ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize) v
      4#usize
  let i1 := Slice.len asks
  let v2 ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i1
  let a := Array.repeat 4#usize false
  let i2 ← f + 2#usize
  firm.words.Rows.new_loop { start := 1#usize, «end» := i2 } e size asks wanted
    { lens := v1, «at» := v2, used := a }

/-- [seed_engine::firm::words::factors]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.factors_loop.body
  (i : Std.Usize) (zeros : Std.U32) (of : Std.Usize) (e : small.Small)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.sweep.Units) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Units)) (alloc.vec.Vec firm.sweep.Units))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let u1 ← firm.sweep.Units.holder i
    let u2 ← firm.sweep.Units.holder u
    let factor ← firm.sweep.Units.minus u1 u2
    let i1 ← zeros >>> u
    let i2 ← lift (i1 &&& 1#u32)
    let factor1 ←
      if i2 = 0#u32
      then
        do
        let u3 ← firm.sweep.Units.holder of
        let u4 ← firm.sweep.Units.holder u
        let u5 ← firm.sweep.Units.minus u3 u4
        let u6 ← firm.sweep.Units.inverse u5 e
        firm.sweep.Units.times factor e u6
      else ok factor
    let out1 ← alloc.vec.Vec.push out factor1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::words::factors]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.factors_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (zeros : Std.U32)
  (of : Std.Usize) (e : small.Small) (out : alloc.vec.Vec firm.sweep.Units) :
  Result (alloc.vec.Vec firm.sweep.Units)
  := do
  loop
    (fun (iter1, out1) => firm.words.factors_loop.body i zeros of e iter1 out1)
    (iter, out)

/-- [seed_engine::firm::words::factors]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.factors
  (keys1 : keys.Keys) (zeros : Std.U32) (of : Std.Usize) :
  Result (alloc.vec.Vec firm.sweep.Units)
  := do
  let e ← keys.Terms.small keys1.terms
  firm.words.factors_loop { start := 0#usize, «end» := keys1.terms.n } 
    keys1.me zeros of e (alloc.vec.Vec.new firm.sweep.Units)

/-- [seed_engine::firm::words::tables]: loop body 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.words.tables_loop.body
  (t : keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (zeros : Std.U32) (all : Slice Std.Usize) (logs : firm.sweep.Logs)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.sweep.Table) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Table)) (alloc.vec.Vec firm.sweep.Table))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some k1 =>
    let i1 ← Slice.index_usize all k1
    let v5 ←
      firm.words.factors
        {
          terms := t,
          me := i,
          «name» := a,
          pairs := v,
          sets := v1,
          seeds := v2,
          crews := v3,
          covers := v4,
          tag := t1,
          origin := o,
          salt := a1,
          «seal» := o1
        } zeros i1
    let s := alloc.vec.Vec.deref v5
    let t2 ← firm.sweep.Table.new logs s
    let out1 ← alloc.vec.Vec.push out t2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::words::tables]: loop 0:
    Source: 'seed-engine/src/firm/words.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.words.tables_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (zeros : Std.U32) (all : Slice Std.Usize)
  (logs : firm.sweep.Logs) (out : alloc.vec.Vec firm.sweep.Table) :
  Result (alloc.vec.Vec firm.sweep.Table)
  := do
  loop
    (fun (iter1, out1) => firm.words.tables_loop.body t i a v v1 v2 v3 v4 t1 o
      a1 o1 zeros all logs iter1 out1)
    (iter, out)

/-- [seed_engine::firm::words::tables]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.tables
  (keys1 : keys.Keys) (zeros : Std.U32) (all : Slice Std.Usize) :
  Result (alloc.vec.Vec firm.sweep.Table)
  := do
  let s ← keys.Terms.small keys1.terms
  let logs ← firm.sweep.Logs.new s
  let i := Slice.len all
  firm.words.tables_loop { start := 0#usize, «end» := i } keys1.terms 
    keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds keys1.crews
    keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal zeros all logs
    (alloc.vec.Vec.new firm.sweep.Table)

/-- [seed_engine::firm::words::under]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.under
  (keys1 : keys.Keys) (label : Array Std.U8 64#usize) (p : (Std.U32 × Std.U32))
  (asks : Slice firm.words.Ask) (wanted : Slice Bool) (provers : Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec store.Data))
  := do
  let (senders, zeros) := p
  let e ← keys.Terms.small keys1.terms
  let i ← core.num.U32.count_ones senders
  let size ← lift (UScalar.cast .Usize i)
  let all ← program.members provers
  let s := alloc.vec.Vec.deref all
  let tables ← firm.words.tables keys1 zeros s
  let rows ← firm.words.Rows.new e keys1.terms.f size asks wanted
  let s1 := alloc.vec.Vec.deref all
  let ((jobs, first), rows1) ← firm.words.Rows.jobs rows s1
  let «prefix» ← lanes.prefix (Rust.toStr "KMAC") (Rust.toStr "seed-engine/firm-word")
  let s2 := alloc.vec.Vec.deref tables
  let s3 := alloc.vec.Vec.deref jobs
  let drawn ← firm.sweep.sweep keys1 («prefix», label) zeros s2 s3
  let s4 := alloc.vec.Vec.deref all
  firm.words.Swept.all { drawn, first, «at» := rows1.at } keys1 s4 asks wanted

/-- [seed_engine::firm::words::of_all]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.of_all
  (keys1 : keys.Keys) (label : Array Std.U8 64#usize) (senders : Std.U32)
  (asks : Slice firm.words.Ask) (wanted : Slice Bool) (provers : Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec store.Data))
  := do
  firm.words.under keys1 label (senders, senders) asks wanted provers

/-- [seed_engine::firm::words::words]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.words
  (keys1 : keys.Keys) (label : Array Std.U8 64#usize) (senders : Std.U32)
  (asks : Slice firm.words.Ask) (wanted : Slice Bool) (of : Std.Usize) :
  Result (alloc.vec.Vec store.Data)
  := do
  let i ← 1#u32 <<< of
  let v ← firm.words.of_all keys1 label senders asks wanted i
  let (v1, _) ← alloc.vec.Vec.swap_remove Global v 0#usize
  ok v1

end seed_engine
