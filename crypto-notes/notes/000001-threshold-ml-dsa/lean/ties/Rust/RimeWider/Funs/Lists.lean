-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Sets
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::lists::raise]: loop body 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop_body]
def _root_.rime_wider.lists.raise_loop.body
  (iter : core.ops.range.Range Std.Usize) (pick : Slice Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize))
    (Slice Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pick)
  | some b =>
    let i ← b - 1#usize
    let i1 ← Slice.index_usize pick i
    let i2 ← i1 + 1#usize
    let s ← Slice.update pick b i2
    ok (cont (iter1, s))

/-- [rime_wider::lists::raise]: loop 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop]
def _root_.rime_wider.lists.raise_loop
  (iter : core.ops.range.Range Std.Usize) (pick : Slice Std.Usize) :
  Result (Slice Std.Usize)
  := do
  loop
    (fun (iter1, pick1) => lists.raise_loop.body iter1 pick1)
    (iter, pick)

/-- [rime_wider::lists::raise]:
    Source: 'rime-wider/src/lists.rs' -/
def _root_.rime_wider.lists.raise
  (pick : Slice Std.Usize) (a : Std.Usize) : Result (Slice Std.Usize) := do
  let i ← a - 1#usize
  let i1 ← Slice.index_usize pick i
  let i2 ← i1 + 1#usize
  let pick1 ← Slice.update pick i i2
  let i3 := Slice.len pick1
  lists.raise_loop { start := a, «end» := i3 } pick1

/-- [rime_wider::lists::rising]: loop body 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop_body]
def _root_.rime_wider.lists.rising_loop.body
  (pick : Slice Std.Usize) (n : Std.Usize) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if a > 0#usize
  then
    let i ← a - 1#usize
    let i1 ← Slice.index_usize pick i
    let i2 := Slice.len pick
    let i3 ← n - i2
    let i4 ← i3 + a
    let i5 ← i4 - 1#usize
    if i1 = i5
    then let a1 ← a - 1#usize
         ok (cont a1)
    else ok (done a)
  else ok (done a)

/-- [rime_wider::lists::rising]: loop 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop]
def _root_.rime_wider.lists.rising_loop
  (pick : Slice Std.Usize) (n : Std.Usize) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => lists.rising_loop.body pick n a1)
    a

/-- [rime_wider::lists::rising]:
    Source: 'rime-wider/src/lists.rs' -/
def _root_.rime_wider.lists.rising
  (pick : Slice Std.Usize) (n : Std.Usize) : Result Std.Usize := do
  let a := Slice.len pick
  lists.rising_loop pick n a

/-- [rime_wider::lists::picked]: loop body 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop_body]
def _root_.rime_wider.lists.picked_loop.body
  (pick : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some a =>
    let i ← Slice.index_usize pick a
    let i1 ← 1#u64 <<< i
    let s1 ← lift (s ||| i1)
    ok (cont (iter1, s1))

/-- [rime_wider::lists::picked]: loop 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop]
def _root_.rime_wider.lists.picked_loop
  (iter : core.ops.range.Range Std.Usize) (pick : Slice Std.Usize)
  (s : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, s1) => lists.picked_loop.body pick iter1 s1)
    (iter, s)

/-- [rime_wider::lists::picked]:
    Source: 'rime-wider/src/lists.rs' -/
def _root_.rime_wider.lists.picked (pick : Slice Std.Usize) : Result Std.U64 := do
  let i := Slice.len pick
  lists.picked_loop { start := 0#usize, «end» := i } pick 0#u64

/-- [rime_wider::lists::all]: loop body 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop_body]
def _root_.rime_wider.lists.all_loop0.body
  (iter : core.ops.range.Range Std.Usize) (pick : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pick)
  | some a =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick a
    let pick1 := index_mut_back a
    ok (cont (iter1, pick1))

/-- [rime_wider::lists::all]: loop 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop]
def _root_.rime_wider.lists.all_loop0
  (iter : core.ops.range.Range Std.Usize) (pick : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, pick1) => lists.all_loop0.body iter1 pick1)
    (iter, pick)

/-- [rime_wider::lists::all]: loop body 1:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop_body]
def _root_.rime_wider.lists.all_loop1.body
  (n : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (pick : alloc.vec.Vec Std.Usize) (more : Bool) :
  Result (ControlFlow ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.Usize) ×
    Bool) (alloc.vec.Vec Std.U64))
  := do
  if more
  then
    let s := alloc.vec.Vec.deref pick
    let i ← lists.picked s
    let out1 ← alloc.vec.Vec.push out i
    let s1 := alloc.vec.Vec.deref pick
    let a ← lists.rising s1 n
    if a != 0#usize
    then
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pick)
      let s3 ← lists.raise s2 a
      let pick1 := deref_mut_back s3
      ok (cont (out1, pick1, true))
    else ok (cont (out1, pick, false))
  else ok (done out)

/-- [rime_wider::lists::all]: loop 1:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop]
def _root_.rime_wider.lists.all_loop1
  (n : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (pick : alloc.vec.Vec Std.Usize) (more : Bool) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (out1, pick1, more1) => lists.all_loop1.body n out1 pick1 more1)
    (out, pick, more)

/-- [rime_wider::lists::all]:
    Source: 'rime-wider/src/lists.rs' -/
def _root_.rime_wider.lists.all
  (n : Std.U16) (count : Std.U16) : Result (alloc.vec.Vec Std.U64) := do
  let n1 ← lift (core.convert.num.FromUsizeU16.from n)
  let count1 ← lift (core.convert.num.FromUsizeU16.from count)
  if count1 > n1
  then ok (alloc.vec.Vec.new Std.U64)
  else
    let pick ← alloc.vec.from_elem core.clone.CloneUsize 0#usize count1
    let pick1 ← lists.all_loop0 { start := 0#usize, «end» := count1 } pick
    lists.all_loop1 n1 (alloc.vec.Vec.new Std.U64) pick1 true

/-- [rime_wider::lists::quorums]: loop body 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop_body]
def _root_.rime_wider.lists.quorums_loop.body
  (count : Std.U16) (n : Std.U16) (list : Slice Std.U64) (i : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some a =>
    let i1 ← Slice.index_usize list a
    let b ← sets.quorum count n i1 i
    ok (cont (iter1, all && b))

/-- [rime_wider::lists::quorums]: loop 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop]
def _root_.rime_wider.lists.quorums_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.U16) (n : Std.U16)
  (list : Slice Std.U64) (i : Std.U16) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => lists.quorums_loop.body count n list i iter1 all1)
    (iter, all)

/-- [rime_wider::lists::quorums]:
    Source: 'rime-wider/src/lists.rs' -/
def _root_.rime_wider.lists.quorums
  (count : Std.U16) (n : Std.U16) (list : Slice Std.U64) (i : Std.U16) :
  Result Bool
  := do
  let i1 := Slice.len list
  lists.quorums_loop { start := 0#usize, «end» := i1 } count n list i true

/-- [rime_wider::lists::with]: loop body 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop_body]
def _root_.rime_wider.lists.with_loop.body
  (list : Slice Std.U64) (i : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i1 ← Slice.index_usize list a
    let b ← sets.has i1 i
    if b
    then
      let i2 ← Slice.index_usize list a
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_wider::lists::with]: loop 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop]
def _root_.rime_wider.lists.with_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U64) (i : Std.U16)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => lists.with_loop.body list i iter1 out1)
    (iter, out)

/-- [rime_wider::lists::with]:
    Source: 'rime-wider/src/lists.rs' -/
def _root_.rime_wider.lists.with
  (list : Slice Std.U64) (i : Std.U16) : Result (alloc.vec.Vec Std.U64) := do
  let i1 := Slice.len list
  lists.with_loop { start := 0#usize, «end» := i1 } list i (alloc.vec.Vec.new
    Std.U64)

/-- [rime_wider::lists::listed]: loop body 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop_body]
def _root_.rime_wider.lists.listed_loop.body
  (list : Slice Std.U64) (s : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let i ← Slice.index_usize list a
    ok (cont (iter1, found || (i = s)))

/-- [rime_wider::lists::listed]: loop 0:
    Source: 'rime-wider/src/lists.rs' -/
@[rust_loop]
def _root_.rime_wider.lists.listed_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U64) (s : Std.U64)
  (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => lists.listed_loop.body list s iter1 found1)
    (iter, found)

/-- [rime_wider::lists::listed]:
    Source: 'rime-wider/src/lists.rs' -/
def _root_.rime_wider.lists.listed (list : Slice Std.U64) (s : Std.U64) : Result Bool := do
  let i := Slice.len list
  lists.listed_loop { start := 0#usize, «end» := i } list s false

end rime_wider
