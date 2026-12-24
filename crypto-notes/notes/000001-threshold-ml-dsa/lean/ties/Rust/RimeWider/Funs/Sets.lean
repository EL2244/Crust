-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::sets::has]:
    Source: 'rime-wider/src/sets.rs' -/
def _root_.rime_wider.sets.has (s : Std.U64) (i : Std.U16) : Result Bool := do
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

/-- [rime_wider::sets::place]: loop body 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime_wider.sets.place_loop.body
  (s : Std.U64) (iter : core.ops.range.Range Std.U16) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done count)
  | some j =>
    let b ← sets.has s j
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [rime_wider::sets::place]: loop 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop]
def _root_.rime_wider.sets.place_loop
  (iter : core.ops.range.Range Std.U16) (s : Std.U64) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => sets.place_loop.body s iter1 count1)
    (iter, count)

/-- [rime_wider::sets::place]:
    Source: 'rime-wider/src/sets.rs' -/
@[reducible]
def _root_.rime_wider.sets.place (s : Std.U64) (i : Std.U16) : Result Std.Usize := do
  sets.place_loop { start := 1#u16, «end» := i } s 0#usize

/-- [rime_wider::sets::size]: loop body 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime_wider.sets.size_loop.body
  (s : Std.U64) (iter : core.ops.range.Range Std.I32) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done count)
  | some b =>
    let i ← s >>> b
    let i1 ← lift (i &&& 1#u64)
    let i2 ← lift (UScalar.cast .Usize i1)
    let count1 ← count + i2
    ok (cont (iter1, count1))

/-- [rime_wider::sets::size]: loop 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop]
def _root_.rime_wider.sets.size_loop
  (iter : core.ops.range.Range Std.I32) (s : Std.U64) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => sets.size_loop.body s iter1 count1)
    (iter, count)

/-- [rime_wider::sets::size]:
    Source: 'rime-wider/src/sets.rs' -/
@[reducible]
def _root_.rime_wider.sets.size (s : Std.U64) : Result Std.Usize := do
  sets.size_loop { start := 0#i32, «end» := 64#i32 } s 0#usize

/-- [rime_wider::sets::quorum]:
    Source: 'rime-wider/src/sets.rs' -/
def _root_.rime_wider.sets.quorum
  (count : Std.U16) (n : Std.U16) (s : Std.U64) (i : Std.U16) :
  Result Bool
  := do
  let i1 ← sets.size s
  let i2 ← lift (core.convert.num.FromUsizeU16.from count)
  if i1 = i2
  then
    let i3 ← n + 1#u16
    let i4 ← sets.place s i3
    let i5 ← lift (core.convert.num.FromUsizeU16.from count)
    if i4 = i5
    then sets.has s i
    else ok false
  else ok false

/-- [rime_wider::sets::members]: loop body 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime_wider.sets.members_loop.body
  (s : Std.U64) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← sets.has s i
    if b
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_wider::sets::members]: loop 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop]
def _root_.rime_wider.sets.members_loop
  (iter : core.ops.range.Range Std.U16) (s : Std.U64)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => sets.members_loop.body s iter1 out1)
    (iter, out)

/-- [rime_wider::sets::members]:
    Source: 'rime-wider/src/sets.rs' -/
@[reducible]
def _root_.rime_wider.sets.members (s : Std.U64) : Result (alloc.vec.Vec Std.U16) := do
  sets.members_loop { start := 1#u16, «end» := 65#u16 } s (alloc.vec.Vec.new
    Std.U16)

/-- [rime_wider::sets::holding]: loop body 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime_wider.sets.holding_loop.body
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

/-- [rime_wider::sets::holding]: loop 0:
    Source: 'rime-wider/src/sets.rs' -/
@[rust_loop]
def _root_.rime_wider.sets.holding_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U64) (g : Std.U64)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => sets.holding_loop.body list g iter1 out1)
    (iter, out)

/-- [rime_wider::sets::holding]:
    Source: 'rime-wider/src/sets.rs' -/
def _root_.rime_wider.sets.holding
  (list : Slice Std.U64) (g : Std.U64) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len list
  sets.holding_loop { start := 0#usize, «end» := i } list g (alloc.vec.Vec.new
    Std.Usize)

/-- [rime_wider::sets::one]:
    Source: 'rime-wider/src/sets.rs' -/
def _root_.rime_wider.sets.one (i : Std.U16) : Result Std.U64 := do
  let i1 ← i - 1#u16
  1#u64 <<< i1

end rime_wider
