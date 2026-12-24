-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.Program
import Rust.SeedEnginePlan.Funs.ProgramFirm
import Rust.SeedEnginePlan.Funs.ProgramSealed
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::{seed_engine::program::Plan}::held]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.held_loop.body
  (p : program.Parties) (v : alloc.vec.Vec program.Folds) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        v i
    match f.ring with
    | program.Ring.Bit => ok (cont (iter1, out))
    | program.Ring.Residue => ok (cont (iter1, out))
    | program.Ring.K => ok (cont (iter1, out))
    | program.Ring.F => ok (cont (iter1, out))
    | program.Ring.Z _ => ok (cont (iter1, out))
    | program.Ring.L wide =>
      if p.folds
      then let out1 ← program.larger n wide
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    | program.Ring.P => ok (cont (iter1, out))
    | program.Ring.Six => ok (cont (iter1, out))
    | program.Ring.Short => ok (cont (iter1, out))
    | program.Ring.P26 => ok (cont (iter1, out))
    | program.Ring.Large => ok (cont (iter1, out))
    | program.Ring.Large6 => ok (cont (iter1, out))

/-- [seed_engine::program::{seed_engine::program::Plan}::held]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.held_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Parties)
  (v : alloc.vec.Vec program.Folds) (n : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.Plan.held_loop.body p v n iter1 out1)
    (iter, out)

/-- [seed_engine::program::{seed_engine::program::Plan}::held]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.held
  (self : program.Plan) (n : Std.Usize) : Result Std.Usize := do
  let i ← program.firm.Plan.folded_bits self
  let out ← program.larger n i
  let i1 := alloc.vec.Vec.len self.folds
  program.Plan.held_loop { start := 0#usize, «end» := i1 } self.parties
    self.folds n out

/-- [seed_engine::program::{seed_engine::program::Plan}::sent]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.sent_loop.body
  (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← r - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i2
    let i3 ← step.senders >>> j
    let i4 ← lift (i3 &&& 1#u32)
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← program.Step.sent step
    let i7 ← i5 * i6
    let sum1 ← sum + i7
    ok (cont (iter1, sum1))

/-- [seed_engine::program::{seed_engine::program::Plan}::sent]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.sent_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (j : Std.Usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => program.Plan.sent_loop.body v v1 r j iter1 sum1)
    (iter, sum)

/-- [seed_engine::program::{seed_engine::program::Plan}::sent]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.sent
  (self : program.Plan) (r : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let b := core.option.Option.is_some self.firm
  if b
  then program.firm.Plan.sent_firm self r j
  else
    let i ← core.num.U32.count_ones self.parties.preparers
    let i1 ← lift (UScalar.cast .Usize i)
    let others ← i1 - 1#usize
    let i2 ← self.parties.preparers >>> j
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← program.Plan.bundled self r
    let i6 ← program.runs.Plan.tail self r
    let i7 ← others * i6
    let i8 ← i5 + i7
    let sum ← i4 * i8
    let i9 ← r - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.rounds i9
    let i10 := alloc.vec.Vec.len v
    let sum1 ←
      program.Plan.sent_loop { start := 0#usize, «end» := i10 } self.steps
        self.rounds r j sum
    let i11 ← program.sealed.Plan.tags_sent self r j
    sum1 + i11

/-- [seed_engine::program::{seed_engine::program::Plan}::replied]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.replied_loop0.body
  (v : Std.Usize) (parts : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) parts
        i
    let i2 ← i1 >>> v
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← 64#usize * i4
    let sum1 ← sum + i5
    ok (cont (iter1, sum1))

/-- [seed_engine::program::{seed_engine::program::Plan}::replied]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.replied_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Std.Usize) (sum : Std.Usize)
  (parts : alloc.vec.Vec Std.U32) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => program.Plan.replied_loop0.body v parts iter1 sum1)
    (iter, sum)

/-- [seed_engine::program::{seed_engine::program::Plan}::replied]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.replied_loop1.body
  (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (v2 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← r - 1#usize
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v3
        i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i2
    let i3 ← program.Step.replied s v2
    let sum1 ← sum + i3
    ok (cont (iter1, sum1))

/-- [seed_engine::program::{seed_engine::program::Plan}::replied]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.replied_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (v2 : Std.Usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => program.Plan.replied_loop1.body v v1 r v2 iter1 sum1)
    (iter, sum)

/-- [seed_engine::program::{seed_engine::program::Plan}::replied]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.replied
  (self : program.Plan) (r : Std.Usize) (v : Std.Usize) :
  Result Std.Usize
  := do
  let sum ← program.runs.Plan.tail self r
  let parts ← program.parts.Plan.parts_in self r
  let b := core.option.Option.is_some self.firm
  let sum1 ←
    if b
    then
      do
      let (_, i) ← program.firm.Plan.tails self r
      let i1 ← program.firm.Plan.appended self r
      i + i1
    else ok sum
  let i := alloc.vec.Vec.len parts
  let sum2 ←
    program.Plan.replied_loop0 { start := 0#usize, «end» := i } v sum1 parts
  let i1 ← r - 1#usize
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.rounds i1
  let i2 := alloc.vec.Vec.len v1
  let sum3 ←
    program.Plan.replied_loop1 { start := 0#usize, «end» := i2 } self.steps
      self.rounds r v sum2
  let i3 ← program.sealed.Plan.sum_replied self r v
  sum3 + i3

end seed_engine
