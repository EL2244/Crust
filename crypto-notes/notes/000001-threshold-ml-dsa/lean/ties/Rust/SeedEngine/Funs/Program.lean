-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::program::members]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.members_loop.body
  (set : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← set >>> j
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::program::members]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.members_loop
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.members_loop.body set iter1 out1)
    (iter, out)

/-- [seed_engine::program::members]:
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.members (set : Std.U32) : Result (alloc.vec.Vec Std.Usize) := do
  program.members_loop { start := 0#usize, «end» := 32#usize } set
    (alloc.vec.Vec.new Std.Usize)

end seed_engine
