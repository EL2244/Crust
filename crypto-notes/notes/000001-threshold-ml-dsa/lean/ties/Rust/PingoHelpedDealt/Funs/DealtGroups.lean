-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::groups::{glaze_helped::dealt::groups::Groups}::seed]: loop body 0:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.groups.Groups.seed_loop.body
  (v : alloc.vec.Vec Std.U32) (group : Std.U32) (low : Std.Usize)
  (high : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i ← high - low
  if i > 1#usize
  then
    let i1 ← low + high
    let middle ← i1 / 2#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        middle
    if i2 <= group
    then ok (cont (middle, high))
    else ok (cont (low, middle))
  else ok (done low)

/-- [glaze_helped::dealt::groups::{glaze_helped::dealt::groups::Groups}::seed]: loop 0:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.groups.Groups.seed_loop
  (v : alloc.vec.Vec Std.U32) (group : Std.U32) (low : Std.Usize)
  (high : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (low1, high1) => dealt.groups.Groups.seed_loop.body v group low1
      high1)
    (low, high)

/-- [glaze_helped::dealt::groups::{glaze_helped::dealt::groups::Groups}::seed]:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
def _root_.glaze_helped.dealt.groups.Groups.seed
  (self : dealt.groups.Groups) (group : Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let high := alloc.vec.Vec.len self.groups
  let low ← dealt.groups.Groups.seed_loop self.groups group 0#usize high
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.groups low
  massert (i = group)
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
    32#usize)) self.seeds low

/-- [glaze_helped::dealt::groups::{glaze_helped::dealt::groups::Groups}::parties]: loop body 0:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.groups.Groups.parties_loop.body
  (v : alloc.vec.Vec Std.Usize) (group : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← group >>> p
    let i1 ← lift (i &&& 1#u32)
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v p
    let i4 ← i2 <<< i3
    let out1 ← lift (out ||| i4)
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::groups::{glaze_helped::dealt::groups::Groups}::parties]: loop 0:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.groups.Groups.parties_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (group : Std.U32) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => dealt.groups.Groups.parties_loop.body v group iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::groups::{glaze_helped::dealt::groups::Groups}::parties]:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
def _root_.glaze_helped.dealt.groups.Groups.parties
  (self : dealt.groups.Groups) (group : Std.U32) : Result Std.U64 := do
  let i := alloc.vec.Vec.len self.set
  dealt.groups.Groups.parties_loop { start := 0#usize, «end» := i } self.set
    group 0#u64

/-- [glaze_helped::dealt::groups::{glaze_helped::dealt::groups::Groups}::pair]:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
def _root_.glaze_helped.dealt.groups.Groups.pair
  (self : dealt.groups.Groups) (l : Std.Usize) :
  Result ((Array Std.U8 32#usize) × Std.U64)
  := do
  let i ← 1#u32 <<< self.me
  let i1 ← 1#u32 <<< l
  let group ← lift (i ||| i1)
  let a ← dealt.groups.Groups.seed self group
  let i2 ← dealt.groups.Groups.parties self group
  ok (a, i2)

end glaze_helped
