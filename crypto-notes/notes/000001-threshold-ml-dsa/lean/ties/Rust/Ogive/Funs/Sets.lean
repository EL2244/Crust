-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::sets::only]:
    Source: 'ogive/src/sets.rs' -/
def _root_.ogive.sets.only (i : Std.U16) : Result Std.U16 := do
  let i1 ← i - 1#u16
  1#u16 <<< i1

/-- [ogive::sets::has]:
    Source: 'ogive/src/sets.rs' -/
def _root_.ogive.sets.has (s : Std.U16) (i : Std.U16) : Result Bool := do
  if i != 0#u16
  then
    if i <= 16#u16
    then
      let i1 ← i - 1#u16
      let i2 ← s >>> i1
      let i3 ← lift (i2 &&& 1#u16)
      ok (i3 = 1#u16)
    else ok false
  else ok false

/-- [ogive::sets::members]: loop body 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop_body]
def _root_.ogive.sets.members_loop.body
  (s : Std.U16) (iter : core.ops.range.Range Std.U16)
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

/-- [ogive::sets::members]: loop 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop]
def _root_.ogive.sets.members_loop
  (iter : core.ops.range.Range Std.U16) (s : Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => sets.members_loop.body s iter1 out1)
    (iter, out)

/-- [ogive::sets::members]:
    Source: 'ogive/src/sets.rs' -/
@[reducible]
def _root_.ogive.sets.members (s : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  sets.members_loop { start := 1#u16, «end» := 17#u16 } s (alloc.vec.Vec.new
    Std.U16)

/-- [ogive::sets::all]:
    Source: 'ogive/src/sets.rs' -/
def _root_.ogive.sets.all (n : Std.U16) : Result Std.U16 := do
  let i ← 1#u32 <<< n
  let i1 ← i - 1#u32
  ok (UScalar.cast .U16 i1)

/-- [ogive::sets::place]: loop body 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop_body]
def _root_.ogive.sets.place_loop.body
  (s : Std.U16) (iter : core.ops.range.Range Std.U16) (count : Std.Usize) :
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

/-- [ogive::sets::place]: loop 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop]
def _root_.ogive.sets.place_loop
  (iter : core.ops.range.Range Std.U16) (s : Std.U16) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => sets.place_loop.body s iter1 count1)
    (iter, count)

/-- [ogive::sets::place]:
    Source: 'ogive/src/sets.rs' -/
@[reducible]
def _root_.ogive.sets.place (s : Std.U16) (i : Std.U16) : Result Std.Usize := do
  sets.place_loop { start := 1#u16, «end» := i } s 0#usize

/-- [ogive::sets::size]:
    Source: 'ogive/src/sets.rs' -/
def _root_.ogive.sets.size (s : Std.U16) : Result Std.Usize := do
  sets.place s 17#u16

/-- [ogive::sets::dealer]: loop body 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop_body]
def _root_.ogive.sets.dealer_loop.body
  (c : Std.U16) (i : Std.U16) : Result (ControlFlow Std.U16 Std.U16) := do
  let b ← sets.has c i
  if b
  then let i1 ← i + 1#u16
       ok (cont i1)
  else ok (done i)

/-- [ogive::sets::dealer]: loop 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop]
def _root_.ogive.sets.dealer_loop (c : Std.U16) (i : Std.U16) : Result Std.U16 := do
  loop
    (fun i1 => sets.dealer_loop.body c i1)
    i

/-- [ogive::sets::dealer]:
    Source: 'ogive/src/sets.rs' -/
@[reducible]
def _root_.ogive.sets.dealer (c : Std.U16) : Result Std.U16 := do
  sets.dealer_loop c 1#u16

/-- [ogive::sets::dealt]: loop body 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop_body]
def _root_.ogive.sets.dealt_loop.body
  (blocks : Slice Std.U16) (i : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i1 ← Slice.index_usize blocks a
    let i2 ← sets.dealer i1
    if i2 = i
    then
      let i3 ← Slice.index_usize blocks a
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [ogive::sets::dealt]: loop 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop]
def _root_.ogive.sets.dealt_loop
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U16)
  (i : Std.U16) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => sets.dealt_loop.body blocks i iter1 out1)
    (iter, out)

/-- [ogive::sets::dealt]:
    Source: 'ogive/src/sets.rs' -/
def _root_.ogive.sets.dealt
  (blocks : Slice Std.U16) (i : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let i1 := Slice.len blocks
  sets.dealt_loop { start := 0#usize, «end» := i1 } blocks i (alloc.vec.Vec.new
    Std.U16)

/-- [ogive::sets::without]: loop body 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop_body]
def _root_.ogive.sets.without_loop.body
  (list1 : Slice Std.U16) (j : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize list1 a
    let b ← sets.has i j
    if b
    then ok (cont (iter1, out))
    else
      let i1 ← Slice.index_usize list1 a
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))

/-- [ogive::sets::without]: loop 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop]
def _root_.ogive.sets.without_loop
  (iter : core.ops.range.Range Std.Usize) (list1 : Slice Std.U16) (j : Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => sets.without_loop.body list1 j iter1 out1)
    (iter, out)

/-- [ogive::sets::without]:
    Source: 'ogive/src/sets.rs' -/
def _root_.ogive.sets.without
  (list1 : Slice Std.U16) (j : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let i := Slice.len list1
  sets.without_loop { start := 0#usize, «end» := i } list1 j (alloc.vec.Vec.new
    Std.U16)

/-- [ogive::sets::index]: loop body 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop_body]
def _root_.ogive.sets.index_loop.body
  (list1 : Slice Std.U16) (c : Std.U16) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len list1
  if a < i
  then
    let i1 ← Slice.index_usize list1 a
    if i1 != c
    then let a1 ← a + 1#usize
         ok (cont a1)
    else ok (done a)
  else ok (done a)

/-- [ogive::sets::index]: loop 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop]
def _root_.ogive.sets.index_loop
  (list1 : Slice Std.U16) (c : Std.U16) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => sets.index_loop.body list1 c a1)
    a

/-- [ogive::sets::index]:
    Source: 'ogive/src/sets.rs' -/
@[reducible]
def _root_.ogive.sets.index (list1 : Slice Std.U16) (c : Std.U16) : Result Std.Usize := do
  sets.index_loop list1 c 0#usize

/-- [ogive::sets::sets]: loop body 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop_body]
def _root_.ogive.sets.sets_loop.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← lift (UScalar.cast .U16 s)
    let i1 ← sets.size i
    if i1 = count
    then
      let i2 ← lift (UScalar.cast .U16 s)
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [ogive::sets::sets]: loop 0:
    Source: 'ogive/src/sets.rs' -/
@[rust_loop]
def _root_.ogive.sets.sets_loop
  (iter : core.ops.range.Range Std.U32) (count : Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => sets.sets_loop.body count iter1 out1)
    (iter, out)

/-- [ogive::sets::sets]:
    Source: 'ogive/src/sets.rs' -/
def _root_.ogive.sets.sets
  (n : Std.U16) (count : Std.Usize) : Result (alloc.vec.Vec Std.U16) := do
  let i ← 1#u32 <<< n
  sets.sets_loop { start := 0#u32, «end» := i } count (alloc.vec.Vec.new
    Std.U16)

end ogive
