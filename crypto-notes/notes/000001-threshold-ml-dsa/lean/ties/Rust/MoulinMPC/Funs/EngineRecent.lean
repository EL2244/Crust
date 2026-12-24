-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::engine::recent::KEPT]
    Source: 'moulin/mpc/src/engine/recent.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.engine.recent.KEPT : Std.Usize := 7#usize

/-- [moulin_mpc::engine::recent::{moulin_mpc::engine::recent::Recent}::position]: loop body 0:
    Source: 'moulin/mpc/src/engine/recent.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.recent.Recent.position_loop.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize)
  (oldest : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, oldest))
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let found1 ← if i = k
                 then ok s
                 else ok found
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        s
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        oldest
    if i1 < i2
    then ok (cont (iter1, found1, s))
    else ok (cont (iter1, found1, oldest))

/-- [moulin_mpc::engine::recent::{moulin_mpc::engine::recent::Recent}::position]: loop 0:
    Source: 'moulin/mpc/src/engine/recent.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.recent.Recent.position_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (k : Std.Usize) (found : Std.Usize)
  (oldest : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, found1, oldest1) => engine.recent.Recent.position_loop.body v
      v1 k iter1 found1 oldest1)
    (iter, found, oldest)

/-- [moulin_mpc::engine::recent::{moulin_mpc::engine::recent::Recent}::position]:
    Source: 'moulin/mpc/src/engine/recent.rs' -/
def _root_.moulin_mpc.engine.recent.Recent.position
  (self : engine.recent.Recent) (k : Std.Usize) :
  Result ((Std.Usize × Bool) × engine.recent.Recent)
  := do
  let found := alloc.vec.Vec.len self.held
  let i := alloc.vec.Vec.len self.held
  let (found1, oldest) ←
    engine.recent.Recent.position_loop { start := 0#usize, «end» := i }
      self.held self.used k found 0#usize
  let i1 := alloc.vec.Vec.len self.held
  let (v, v1, found2, fresh) ←
    if found1 = i1
    then
      do
      let (v2, v3, i2) ←
        if found1 < engine.recent.KEPT
        then
          do
          let v4 ← alloc.vec.Vec.push self.held k
          let v5 ← alloc.vec.Vec.push self.used 0#usize
          ok (v4, v5, found1)
        else
          do
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) self.held oldest
          let v4 := index_mut_back k
          ok (v4, self.used, oldest)
      ok (v2, v3, i2, true)
    else ok (self.held, self.used, found1, false)
  let i2 ← self.time + 1#usize
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      v1 found2
  let v2 := index_mut_back i2
  ok ((found2, fresh), { held := v, used := v2, time := i2 })

/-- [moulin_mpc::engine::recent::{moulin_mpc::engine::recent::Recent}::new]:
    Source: 'moulin/mpc/src/engine/recent.rs' -/
def _root_.moulin_mpc.engine.recent.Recent.new : Result engine.recent.Recent := do
  ok
    {
      held := (alloc.vec.Vec.new Std.Usize),
      used := (alloc.vec.Vec.new Std.Usize),
      time := 0#usize
    }

end moulin_mpc
