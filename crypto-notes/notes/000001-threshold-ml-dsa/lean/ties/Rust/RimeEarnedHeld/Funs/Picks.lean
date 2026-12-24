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

/-- [rime_earned::picks::raise]: loop body 0:
    Source: 'rime-earned/src/picks.rs' -/
@[rust_loop_body]
def _root_.rime_earned.picks.raise_loop.body
  (iter : core.ops.range.Range Std.Usize) (pick1 : Slice Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize))
    (Slice Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pick1)
  | some b =>
    let i ← b - 1#usize
    let i1 ← Slice.index_usize pick1 i
    let i2 ← i1 + 1#usize
    let s ← Slice.update pick1 b i2
    ok (cont (iter1, s))

/-- [rime_earned::picks::raise]: loop 0:
    Source: 'rime-earned/src/picks.rs' -/
@[rust_loop]
def _root_.rime_earned.picks.raise_loop
  (iter : core.ops.range.Range Std.Usize) (pick1 : Slice Std.Usize) :
  Result (Slice Std.Usize)
  := do
  loop
    (fun (iter1, pick2) => picks.raise_loop.body iter1 pick2)
    (iter, pick1)

/-- [rime_earned::picks::raise]:
    Source: 'rime-earned/src/picks.rs' -/
def _root_.rime_earned.picks.raise
  (pick1 : Slice Std.Usize) (a : Std.Usize) : Result (Slice Std.Usize) := do
  let i ← a - 1#usize
  let i1 ← Slice.index_usize pick1 i
  let i2 ← i1 + 1#usize
  let pick2 ← Slice.update pick1 i i2
  let i3 := Slice.len pick2
  picks.raise_loop { start := a, «end» := i3 } pick2

/-- [rime_earned::picks::rising]: loop body 0:
    Source: 'rime-earned/src/picks.rs' -/
@[rust_loop_body]
def _root_.rime_earned.picks.rising_loop.body
  (pick1 : Slice Std.Usize) (n : Std.Usize) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if a > 0#usize
  then
    let i ← a - 1#usize
    let i1 ← Slice.index_usize pick1 i
    let i2 := Slice.len pick1
    let i3 ← n - i2
    let i4 ← i3 + a
    let i5 ← i4 - 1#usize
    if i1 = i5
    then let a1 ← a - 1#usize
         ok (cont a1)
    else ok (done a)
  else ok (done a)

/-- [rime_earned::picks::rising]: loop 0:
    Source: 'rime-earned/src/picks.rs' -/
@[rust_loop]
def _root_.rime_earned.picks.rising_loop
  (pick1 : Slice Std.Usize) (n : Std.Usize) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => picks.rising_loop.body pick1 n a1)
    a

/-- [rime_earned::picks::rising]:
    Source: 'rime-earned/src/picks.rs' -/
def _root_.rime_earned.picks.rising
  (pick1 : Slice Std.Usize) (n : Std.Usize) : Result Std.Usize := do
  let a := Slice.len pick1
  picks.rising_loop pick1 n a

/-- [rime_earned::picks::next]:
    Source: 'rime-earned/src/picks.rs' -/
def _root_.rime_earned.picks.next
  (pick1 : Slice Std.Usize) (n : Std.Usize) :
  Result (Bool × (Slice Std.Usize))
  := do
  let a ← picks.rising pick1 n
  let pick2 ← if a != 0#usize
              then picks.raise pick1 a
              else ok pick1
  ok (a != 0#usize, pick2)

/-- [rime_earned::picks::first]: loop body 0:
    Source: 'rime-earned/src/picks.rs' -/
@[rust_loop_body]
def _root_.rime_earned.picks.first_loop.body
  (iter : core.ops.range.Range Std.Usize) (pick1 : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pick1)
  | some a =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 a
    let pick2 := index_mut_back a
    ok (cont (iter1, pick2))

/-- [rime_earned::picks::first]: loop 0:
    Source: 'rime-earned/src/picks.rs' -/
@[rust_loop]
def _root_.rime_earned.picks.first_loop
  (iter : core.ops.range.Range Std.Usize) (pick1 : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, pick2) => picks.first_loop.body iter1 pick2)
    (iter, pick1)

/-- [rime_earned::picks::first]:
    Source: 'rime-earned/src/picks.rs' -/
def _root_.rime_earned.picks.first (count : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let pick1 ← alloc.vec.from_elem core.clone.CloneUsize 0#usize count
  picks.first_loop { start := 0#usize, «end» := count } pick1

end rime_earned
