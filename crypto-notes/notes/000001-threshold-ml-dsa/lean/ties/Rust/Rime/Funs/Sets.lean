-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::sets::index_of]: loop body 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime.sets.index_of_loop.body
  (list : Slice Std.Usize) (k : Std.Usize) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len list
  if a < i
  then
    let i1 ← Slice.index_usize list a
    if i1 != k
    then let a1 ← a + 1#usize
         ok (cont a1)
    else ok (done a)
  else ok (done a)

/-- [rime::sets::index_of]: loop 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop]
def _root_.rime.sets.index_of_loop
  (list : Slice Std.Usize) (k : Std.Usize) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => sets.index_of_loop.body list k a1)
    a

/-- [rime::sets::index_of]:
    Source: 'rime/src/sets.rs' -/
@[reducible]
def _root_.rime.sets.index_of
  (list : Slice Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  sets.index_of_loop list k 0#usize

/-- [rime::sets::has]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.has (s : Std.U16) (i : Std.U16) : Result Bool := do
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

/-- [rime::sets::place]: loop body 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime.sets.place_loop.body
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

/-- [rime::sets::place]: loop 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop]
def _root_.rime.sets.place_loop
  (iter : core.ops.range.Range Std.U16) (s : Std.U16) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => sets.place_loop.body s iter1 count1)
    (iter, count)

/-- [rime::sets::place]:
    Source: 'rime/src/sets.rs' -/
@[reducible]
def _root_.rime.sets.place (s : Std.U16) (i : Std.U16) : Result Std.Usize := do
  sets.place_loop { start := 1#u16, «end» := i } s 0#usize

/-- [rime::sets::size]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.size (s : Std.U16) : Result Std.U16 := do
  let i ← sets.place s 17#u16
  ok (UScalar.cast .U16 i)

/-- [rime::sets::sets]: loop body 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime.sets.sets_loop.body
  (count : Std.U16) (iter : core.ops.range.Range Std.U32)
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

/-- [rime::sets::sets]: loop 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop]
def _root_.rime.sets.sets_loop
  (iter : core.ops.range.Range Std.U32) (count : Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => sets.sets_loop.body count iter1 out1)
    (iter, out)

/-- [rime::sets::sets]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.sets
  (n : Std.U16) (count : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let i ← 1#u32 <<< n
  sets.sets_loop { start := 0#u32, «end» := i } count (alloc.vec.Vec.new
    Std.U16)

/-- [rime::sets::pieces]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.pieces
  (t : Std.U16) (n : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let i ← t - 1#u16
  sets.sets n i

/-- [rime::sets::members]: loop body 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime.sets.members_loop.body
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

/-- [rime::sets::members]: loop 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop]
def _root_.rime.sets.members_loop
  (iter : core.ops.range.Range Std.U16) (s : Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => sets.members_loop.body s iter1 out1)
    (iter, out)

/-- [rime::sets::members]:
    Source: 'rime/src/sets.rs' -/
@[reducible]
def _root_.rime.sets.members (s : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  sets.members_loop { start := 1#u16, «end» := 17#u16 } s (alloc.vec.Vec.new
    Std.U16)

/-- [rime::sets::first]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.first
  (failed : Std.U16) (j : Std.U16) (passes : Bool) : Result Std.U16 := do
  if failed = 0#u16
  then if passes
       then ok failed
       else ok j
  else ok failed

/-- [rime::sets::index]: loop body 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime.sets.index_loop.body
  (list : Slice Std.U16) (c : Std.U16) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len list
  if a < i
  then
    let i1 ← Slice.index_usize list a
    if i1 != c
    then let a1 ← a + 1#usize
         ok (cont a1)
    else ok (done a)
  else ok (done a)

/-- [rime::sets::index]: loop 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop]
def _root_.rime.sets.index_loop
  (list : Slice Std.U16) (c : Std.U16) (a : Std.Usize) : Result Std.Usize := do
  loop
    (fun a1 => sets.index_loop.body list c a1)
    a

/-- [rime::sets::index]:
    Source: 'rime/src/sets.rs' -/
@[reducible]
def _root_.rime.sets.index (list : Slice Std.U16) (c : Std.U16) : Result Std.Usize := do
  sets.index_loop list c 0#usize

/-- [rime::sets::dealer]: loop body 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime.sets.dealer_loop.body
  (c : Std.U16) (i : Std.U16) : Result (ControlFlow Std.U16 Std.U16) := do
  let b ← sets.has c i
  if b
  then let i1 ← i + 1#u16
       ok (cont i1)
  else ok (done i)

/-- [rime::sets::dealer]: loop 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop]
def _root_.rime.sets.dealer_loop (c : Std.U16) (i : Std.U16) : Result Std.U16 := do
  loop
    (fun i1 => sets.dealer_loop.body c i1)
    i

/-- [rime::sets::dealer]:
    Source: 'rime/src/sets.rs' -/
@[reducible]
def _root_.rime.sets.dealer (c : Std.U16) : Result Std.U16 := do
  sets.dealer_loop c 1#u16

/-- [rime::sets::dealt]: loop body 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime.sets.dealt_loop.body
  (i : Std.U16) (all : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) all a
    let i2 ← sets.dealer i1
    if i2 = i
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) all
          a
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime::sets::dealt]: loop 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop]
def _root_.rime.sets.dealt_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U16)
  (all : alloc.vec.Vec Std.U16) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => sets.dealt_loop.body i all iter1 out1)
    (iter, out)

/-- [rime::sets::dealt]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.dealt
  (t : Std.U16) (n : Std.U16) (i : Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let all ← sets.pieces t n
  let i1 := alloc.vec.Vec.len all
  sets.dealt_loop { start := 0#usize, «end» := i1 } i all (alloc.vec.Vec.new
    Std.U16)

/-- [rime::sets::without]: loop body 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop_body]
def _root_.rime.sets.without_loop.body
  (list : Slice Std.U16) (j : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize list a
    let b ← sets.has i j
    if b
    then ok (cont (iter1, out))
    else
      let i1 ← Slice.index_usize list a
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))

/-- [rime::sets::without]: loop 0:
    Source: 'rime/src/sets.rs' -/
@[rust_loop]
def _root_.rime.sets.without_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U16) (j : Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => sets.without_loop.body list j iter1 out1)
    (iter, out)

/-- [rime::sets::without]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.without
  (list : Slice Std.U16) (j : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let i := Slice.len list
  sets.without_loop { start := 0#usize, «end» := i } list j (alloc.vec.Vec.new
    Std.U16)

/-- [rime::sets::held]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.held
  (t : Std.U16) (n : Std.U16) (i : Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let v ← sets.pieces t n
  let s := alloc.vec.Vec.deref v
  sets.without s i

/-- [rime::sets::common]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.common
  (t : Std.U16) (n : Std.U16) (i : Std.U16) (j : Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let v ← sets.held t n i
  let s := alloc.vec.Vec.deref v
  sets.without s j

/-- [rime::sets::quorum]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.quorum
  (t : Std.U16) (n : Std.U16) (s : Std.U16) (i : Std.U16) : Result Bool := do
  let i1 ← sets.size s
  if i1 = t
  then
    let i2 ← n + 1#u16
    let i3 ← sets.place s i2
    let i4 ← lift (core.convert.num.FromUsizeU16.from t)
    if i3 = i4
    then sets.has s i
    else ok false
  else ok false

/-- [rime::sets::sent]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.sent
  (t : Std.U16) (n : Std.U16) (i : Std.U16) (j : Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let v ← sets.dealt t n i
  let s := alloc.vec.Vec.deref v
  sets.without s j

/-- [rime::sets::others_in]:
    Source: 'rime/src/sets.rs' -/
def _root_.rime.sets.others_in
  (s : Std.U16) (i : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let i1 ← i - 1#u16
  let i2 ← 1#u16 <<< i1
  let i3 ← lift (~~~ i2)
  let i4 ← lift (s &&& i3)
  sets.members i4

end rime
