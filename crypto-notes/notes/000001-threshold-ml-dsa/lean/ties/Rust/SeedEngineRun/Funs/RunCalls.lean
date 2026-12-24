-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRun.Types
import Rust.SeedEngineRun.Funs.Run
import Rust.SeedEngineRun.Funs.RunFirm
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::run::{seed_engine::run::Run}::take]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.take
  (self : run.Run) (keys1 : keys.Keys) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let b := core.option.Option.is_some self.firm
  if b
  then run.firm.Run.take_firm self keys1 reply
  else
    let b1 ← run.Run.fits self keys1
    let (self1, result) ←
      if b1
      then
        match self.stage with
        | run.Stage.Joined =>
          do
          let (result1, self2) ← run.Run.joined self keys1 reply
          ok (self2, result1)
        | run.Stage.Ready => ok (self, core.result.Result.Err Abort.Order)
        | run.Stage.Prepared => ok (self, core.result.Result.Err Abort.Order)
        | run.Stage.Sent =>
          do
          let (result1, self2) ← run.Run.taken self reply
          ok (self2, result1)
        | run.Stage.Verdict => ok (self, core.result.Result.Err Abort.Order)
        | run.Stage.Passed => ok (self, core.result.Result.Err Abort.Order)
        | run.Stage.Stopped => ok (self, core.result.Result.Err Abort.Order)
      else ok (self, core.result.Result.Err Abort.Order)
    run.Run.ends { self1 with stage := run.Stage.Ready } result

/-- [seed_engine::run::{seed_engine::run::Run}::send]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.send
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run)
  := do
  let b := core.option.Option.is_some self.firm
  if b
  then run.firm.Run.send_firm self keys1
  else
    let (result, self1) ← run.Run.message self keys1
    run.Run.ends self1 result

/-- [seed_engine::run::{seed_engine::run::Run}::finish]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.finish_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) s.points i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) s.values i
    let v := index_mut_back1 store.Data.None
    let v1 := index_mut_back store.Data.None
    ok (cont (iter1, { s with points := v1, values := v }))

/-- [seed_engine::run::{seed_engine::run::Run}::finish]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.finish_loop
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result store.Store
  := do
  loop
    (fun (iter1, s1) => run.Run.finish_loop.body iter1 s1)
    (iter, s)

/-- [seed_engine::run::{seed_engine::run::Run}::finish]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.finish
  (self : run.Run) (reply : Slice Std.U8) :
  Result ((core.result.Result (Array Std.U8 64#usize) Abort) × run.Run)
  := do
  let b := core.option.Option.is_some self.firm
  if b
  then run.firm.Run.finish_firm self reply
  else
    let result ← run.Run.passes self reply
    let i := alloc.vec.Vec.len self.plan.nodes
    let s ←
      run.Run.finish_loop { start := self.plan.own_wires, «end» := i }
        self.store
    let v ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) self.kept
    run.Run.ends { self with stage := run.Stage.Passed, store := s, kept := v }
      result

end seed_engine
