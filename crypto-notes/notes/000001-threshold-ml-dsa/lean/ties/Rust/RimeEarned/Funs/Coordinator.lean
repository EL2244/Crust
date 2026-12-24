-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::coordinator::present]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.present_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some l =>
    let v ← Slice.index_usize replies l
    let b ← alloc.vec.Vec.is_empty Global v
    ok (cont (iter1, all && (¬ b)))

/-- [rime_earned::coordinator::present]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.present_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => coordinator.present_loop.body replies iter1 all1)
    (iter, all)

/-- [rime_earned::coordinator::present]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.present
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len replies
  let all ←
    coordinator.present_loop { start := 0#usize, «end» := i } replies true
  if all
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Nobody)

end rime_earned
