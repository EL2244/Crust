-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pieces::sets::has]:
    Source: 'rime-wider/src/sets.rs' -/
def _root_.rime_earned.pieces.sets.has (s : Std.U64) (i : Std.U16) : Result Bool := do
  if i != 0#u16
  then
    if i <= 64#u16
    then
      let i1 ← i - 1#u16
      let i2 ← s >>> i1
      let i3 ← lift (i2 &&& 1#u64)
      ok (i3 = 1#u64)
    else ok false
  else ok false

/-- [rime_earned::pieces::sets::one]:
    Source: 'rime-wider/src/sets.rs' -/
def _root_.rime_earned.pieces.sets.one (i : Std.U16) : Result Std.U64 := do
  let i1 ← i - 1#u16
  1#u64 <<< i1

/-- [rime_earned::pieces::sets::holding]: loop body 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.sets.holding_loop.body
  (list : Slice Std.U64) (g : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize list a
    let i1 ← lift (i &&& g)
    if i1 = g
    then let out1 ← alloc.vec.Vec.push out a
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::pieces::sets::holding]: loop 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.sets.holding_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U64) (g : Std.U64)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pieces.sets.holding_loop.body list g iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::sets::holding]:
    Source: 'rime-wider/src/sets.rs' -/
def _root_.rime_earned.pieces.sets.holding
  (list : Slice Std.U64) (g : Std.U64) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len list
  pieces.sets.holding_loop { start := 0#usize, «end» := i } list g
    (alloc.vec.Vec.new Std.Usize)

end rime_earned
