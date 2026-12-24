-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.Keep
import Rust.Std.Extra.SliceDefault
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::coordinator::bytes]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.bytes
  (got : Slice (Option (alloc.vec.Vec Std.U8))) (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let o ← Slice.index_usize got j
  match o with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default Std.U8
  | some x => ok (alloc.vec.Vec.deref x)

/-- [frazil_robust::coordinator::body]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.body
  («name» : frazil.view.Name) (a : Slice Std.U8) (b : Slice Std.U8)
  (c : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← frazil.view.Name.put «name» 8#usize (alloc.vec.Vec.new Std.U8)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 c

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Blame}::fault]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Blame.fault
  (self : coordinator.Blame) (j : Std.Usize) (came : Bool) :
  Result coordinator.Blame
  := do
  if came
  then
    let i ← 1#u32 <<< j
    let i1 ← lift (self.named ||| i)
    ok { self with named := i1 }
  else
    let i ← 1#u32 <<< j
    let i1 ← lift (self.late ||| i)
    ok { self with late := i1 }

/-- [frazil_robust::coordinator::{impl core::default::Default for frazil_robust::coordinator::Blame}::default]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Blame.Insts.CoreDefaultDefault.default
  : Result coordinator.Blame := do
  ok
    {
      named := (core.default.DefaultU32.default),
      late := (core.default.DefaultU32.default)
    }

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Blame}::any]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Blame.any (self : coordinator.Blame) : Result Std.U32 := do
  ok (self.named ||| self.late)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::forget]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.forget_loop.body
  (i : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))) ((alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some j =>
    let i1 ← i >>> j
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then
      let (v2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) v j
      let v3 ← alloc.vec.Vec.clear Global v2
      let (v4, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) v1 j
      let v5 ← alloc.vec.Vec.clear Global v4
      let v6 := index_mut_back1 v5
      let v7 := index_mut_back v3
      ok (cont (iter1, v7, v6))
    else ok (cont (iter1, v, v1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::forget]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.forget_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) ×
    (alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))))
  := do
  loop
    (fun (iter1, v2, v3) => coordinator.Coordinator.forget_loop.body i iter1 v2
      v3)
    (iter, v, v1)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::forget]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.forget
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let i := alloc.vec.Vec.len self.owed
  let (v, v1) ←
    coordinator.Coordinator.forget_loop { start := 0#usize, «end» := i }
      self.named self.owed self.again
  ok { self with owed := v, again := v1 }

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::find]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.find_loop.body
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (b : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.batches
  if b < i
  then
    let (s, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (watch.Stored
        × Std.Usize × Std.U32)) self.batches b
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 s.digest
        digest
    if b1
    then let b2 ← b + 1#usize
         ok (cont b2)
    else ok (done b)
  else ok (done b)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::find]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.find_loop
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (b : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun b1 => coordinator.Coordinator.find_loop.body self digest b1)
    b

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::find]:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Coordinator.find
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  coordinator.Coordinator.find_loop self digest 0#usize

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::owe]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.owe_loop.body
  («to» : Std.U32) (kind : Std.U8) (body : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i ← «to» >>> j
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) v j
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 body
      let v3 ← alloc.vec.Vec.push v1 (kind, v2)
      let v4 := index_mut_back v3
      ok (cont (iter1, v4))
    else ok (cont (iter1, v))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::owe]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.owe_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  («to» : Std.U32) (kind : Std.U8) (body : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.owe_loop.body «to» kind body
      iter1 v1)
    (iter, v)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::owe]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.owe
  (self : coordinator.Coordinator) («to» : Std.U32) (kind : Std.U8)
  (body : Slice Std.U8) :
  Result coordinator.Coordinator
  := do
  let i := alloc.vec.Vec.len self.owed
  let v ←
    coordinator.Coordinator.owe_loop { start := 0#usize, «end» := i } 
      self.owed «to» kind body
  ok { self with owed := v }

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::spend]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.spend
  (self : coordinator.Coordinator) (kind : Std.Usize)
  («name» : frazil.view.Name) :
  Result coordinator.Coordinator
  := do
  let b ← coordinator.Coordinator.find self «name».batch
  let i := alloc.vec.Vec.len self.batches
  if b < i
  then
    let i1 ← Array.index_usize self.counts.spent kind
    let i2 ← i1 + 1#u64
    let (_, index_mut_back) ← Array.index_mut_usize self.counts.spent kind
    let ((s, i3, i4), index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (watch.Stored × Std.Usize × Std.U32)) self.batches b
    let i5 ← i3 - 1#usize
    let v := index_mut_back1 (s, i5, i4)
    let (_, i6, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (watch.Stored
        × Std.Usize × Std.U32)) v b
    if i6 = 0#usize
    then
      let ((s1, _, _), v1) ← alloc.vec.Vec.remove Global v b
      let «to» ← items.Source.preparers s1.source
      let a := index_mut_back i2
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ 3#u8 ]))
      let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v2 ← coordinator.body «name» s2 s3 s4
      let s5 := alloc.vec.Vec.deref v2
      coordinator.Coordinator.owe
        { self with batches := v1, counts := { self.counts with spent := a } }
        «to» letter.SPEND s5
    else
      let a := index_mut_back i2
      ok { self with batches := v, counts := { self.counts with spent := a } }
  else ok self

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::left]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.left
  (self : coordinator.Coordinator) («name» : frazil.view.Name) :
  Result Std.U32
  := do
  let b ← coordinator.Coordinator.find self «name».batch
  let i := alloc.vec.Vec.len self.batches
  if b < i
  then
    let (_, _, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (watch.Stored
        × Std.Usize × Std.U32)) self.batches b
    ok i1
  else ok 0#u32

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::keep]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.keep
  (self : coordinator.Coordinator) (kind : Std.Usize)
  («name» : frazil.view.Name) :
  Result coordinator.Coordinator
  := do
  let i ← coordinator.Coordinator.left self «name»
  let i1 ← core.num.U32.count_ones i
  let i2 ← lift (UScalar.cast .Usize i1)
  if i2 >= self.group.profile.t
  then
    let (v, index_mut_back) ← Array.index_mut_usize self.free kind
    let v1 ← alloc.vec.Vec.push v «name»
    let a := index_mut_back v1
    ok { self with free := a }
  else coordinator.Coordinator.spend self kind «name»

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::sift]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.sift_loop.body
  (kind : Std.Usize) (all : alloc.vec.Vec frazil.view.Name)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.view.Name) all i
    let self1 ← coordinator.Coordinator.keep self kind n
    ok (cont (iter1, self1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::sift]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.sift_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (kind : Std.Usize) (all : alloc.vec.Vec frazil.view.Name) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.sift_loop.body kind all
      iter1 self1)
    (iter, self)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::sift]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.sift
  (self : coordinator.Coordinator) (kind : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let (v, index_mut_back) ← Array.index_mut_usize self.free kind
  let (all, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault frazil.view.Name) v
  let i := alloc.vec.Vec.len all
  let a := index_mut_back v1
  coordinator.Coordinator.sift_loop { start := 0#usize, «end» := i }
    { self with free := a } kind all

/-- [frazil_robust::coordinator::fewest]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.fewest_loop.body
  (late : Slice Std.Usize) (stays : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize late k
    let i1 ← Slice.index_usize stays i
    let i2 ← Slice.index_usize late out
    let i3 ← Slice.index_usize stays i2
    if i1 < i3
    then ok (cont (iter1, k))
    else ok (cont (iter1, out))

/-- [frazil_robust::coordinator::fewest]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.fewest_loop
  (iter : core.ops.range.Range Std.Usize) (late : Slice Std.Usize)
  (stays : Slice Std.U64) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => coordinator.fewest_loop.body late stays iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::fewest]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.fewest
  (late : Slice Std.Usize) (stays : Slice Std.U64) : Result Std.Usize := do
  let i := Slice.len late
  coordinator.fewest_loop { start := 0#usize, «end» := i } late stays 0#usize

/-- [frazil_robust::coordinator::trim]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trim_loop.body
  (stays : Slice Std.U64) (room : Std.Usize) (late : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let i := alloc.vec.Vec.len late
  if i > room
  then
    let s := alloc.vec.Vec.deref late
    let out ← coordinator.fewest s stays
    let (_, late1) ← alloc.vec.Vec.remove Global late out
    ok (cont late1)
  else ok (done late)

/-- [frazil_robust::coordinator::trim]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trim_loop
  (late : alloc.vec.Vec Std.Usize) (stays : Slice Std.U64) (room : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun late1 => coordinator.trim_loop.body stays room late1)
    late

/-- [frazil_robust::coordinator::trim]:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.trim
  (late : alloc.vec.Vec Std.Usize) (stays : Slice Std.U64) (room : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  coordinator.trim_loop late stays room

/-- [frazil_robust::coordinator::unnamed]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.unnamed_loop.body
  (late : Slice Std.Usize) (named : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize late i
    let i2 ← named >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 0#u32
    then
      let i4 ← Slice.index_usize late i
      let out1 ← alloc.vec.Vec.push out i4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil_robust::coordinator::unnamed]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.unnamed_loop
  (iter : core.ops.range.Range Std.Usize) (late : Slice Std.Usize)
  (named : Std.U32) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.unnamed_loop.body late named iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::unnamed]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.unnamed
  (late : Slice Std.Usize) (named : Std.U32) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len late
  coordinator.unnamed_loop { start := 0#usize, «end» := i } late named
    (alloc.vec.Vec.new Std.Usize)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::queue]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.queue_loop.body
  (new : Slice Std.Usize) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let s := alloc.vec.Vec.deref v1
    let v2 ← coordinator.trim v s room
    let i1 ← Slice.index_usize new i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i1
    let i3 ← i2 + 1#u64
    let i4 ← Slice.index_usize new i
    let v3 ← alloc.vec.Vec.push v2 i4
    let v4 := index_mut_back i3
    ok (cont (iter1, v3, v4))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::queue]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.queue_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U64) (new : Slice Std.Usize) (room : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v2, v3) => coordinator.Coordinator.queue_loop.body new room
      iter1 v2 v3)
    (iter, v, v1)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::queue]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.queue
  (self : coordinator.Coordinator) (new : Slice Std.Usize) :
  Result coordinator.Coordinator
  := do
  let i ← core.num.U32.count_ones self.named
  let i1 ← lift (UScalar.cast .Usize i)
  let room ← lift (core.num.Usize.saturating_sub self.terms.f i1)
  let s := alloc.vec.Vec.deref self.late
  let v ← coordinator.unnamed s self.named
  let i2 := Slice.len new
  let (v1, v2) ←
    coordinator.Coordinator.queue_loop { start := 0#usize, «end» := i2 } v
      self.stays new room
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← coordinator.trim v1 s1 room
  ok { self with late := v3, stays := v2 }

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::active]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.active_loop.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← 1#u32 <<< i1
    let i3 ← lift (~~~ i2)
    let out1 ← lift (out &&& i3)
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::active]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.active_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.active_loop.body v iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::active]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.active
  (self : coordinator.Coordinator) : Result Std.U32 := do
  let i ← frazil.profile.Profile.all self.group.profile
  let i1 ← lift (~~~ self.named)
  let out ← lift (i &&& i1)
  let i2 := alloc.vec.Vec.len self.late
  coordinator.Coordinator.active_loop { start := 0#usize, «end» := i2 }
    self.late out

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::settle]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.settle_loop.body
  (i : Std.U32) (i1 : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (watch.Stored × Std.Usize × Std.U32))) (alloc.vec.Vec (watch.Stored ×
    Std.Usize × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let i2 ← coordinator.Blame.any { named := i, late := i1 }
    let i3 ← lift (~~~ i2)
    let ((s, i4, i5), index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (watch.Stored × Std.Usize × Std.U32)) v b
    let i6 ← lift (i5 &&& i3)
    let v1 := index_mut_back (s, i4, i6)
    ok (cont (iter1, v1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::settle]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.settle_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32)) (i : Std.U32)
  (i1 : Std.U32) :
  Result (alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32))
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.settle_loop.body i i1 iter1 v1)
    (iter, v)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::settle]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.settle
  (self : coordinator.Coordinator) (blame : coordinator.Blame) :
  Result coordinator.Coordinator
  := do
  let i ← coordinator.Blame.any blame
  let i1 ← coordinator.Coordinator.active self
  let hit ← lift (i &&& i1)
  let i2 ← lift (self.named ||| blame.named)
  let i3 ← core.num.U32.count_ones i2
  let i4 ← lift (UScalar.cast .Usize i3)
  if i4 > self.terms.f
  then ok { self with broken := true }
  else
    let i5 ← lift (self.named ||| blame.named)
    let i6 ← lift (~~~ i5)
    let i7 ← lift (hit &&& i6)
    let v ← seed_engine.program.members i7
    let s := alloc.vec.Vec.deref v
    let self1 ← coordinator.Coordinator.queue { self with named := i5 } s
    let i8 ← core.num.U32.count_ones hit
    let i9 ← lift (UScalar.cast .U64 i8)
    let i10 ← self1.counts.events + i9
    let i11 := alloc.vec.Vec.len self1.batches
    let v1 ←
      coordinator.Coordinator.settle_loop { start := 0#usize, «end» := i11 }
        self1.batches blame.named blame.late
    let self2 ←
      coordinator.Coordinator.sift
        {
          self1
            with
            batches := v1, counts := { self1.counts with events := i10 }
        } 0#usize
    let self3 ← coordinator.Coordinator.sift self2 1#usize
    let self4 ← coordinator.Coordinator.sift self3 2#usize
    coordinator.Coordinator.forget self4

/-- [frazil_robust::coordinator::repeat]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.repeat_loop.body
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize)
  (again : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done again)
  | some k =>
    let (i, _) ← Slice.index_usize parts k
    if i > letter.ABANDON
    then
      let p ← Slice.index_usize parts k
      let p1 ← (BuiltinClone (Std.U8 × (alloc.vec.Vec Std.U8))).clone p
      let again1 ← alloc.vec.Vec.push again p1
      ok (cont (iter1, again1))
    else ok (cont (iter1, again))

/-- [frazil_robust::coordinator::repeat]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.repeat_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8)))
  (again : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, again1) => coordinator.repeat_loop.body parts iter1 again1)
    (iter, again)

/-- [frazil_robust::coordinator::repeat]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.repeat
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8)))
  (again : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len parts
  coordinator.repeat_loop { start := 0#usize, «end» := i } parts again

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::owed_to]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.owed_to
  (self : coordinator.Coordinator) (j : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × coordinator.Coordinator)
  := do
  let (v, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) self.owed j
  let (parts, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Std.U8 ×
      (alloc.vec.Vec Std.U8))) v
  let i := alloc.vec.Vec.len parts
  let room ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize i letter.MOST_PARTS
  let (v2, parts1) ←
    alloc.vec.Vec.split_off core.core.clone.CloneGlobal parts room
  let v3 := index_mut_back v1
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) v3 j
  let s := alloc.vec.Vec.deref parts1
  let (v4, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) self.again j
  let v5 ← coordinator.repeat s v4
  let i1 ← 1#u32 <<< j
  let i2 ← lift (self.written ||| i1)
  let s1 := alloc.vec.Vec.deref parts1
  let v6 ← letter.seal s1
  let v7 := index_mut_back1 v2
  let v8 := index_mut_back2 v5
  ok (v6, { self with owed := v7, written := i2, again := v8 })

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::rest]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.rest_loop.body
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8)))) (coordinator.Coordinator × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.U8 × (alloc.vec.Vec Std.U8)))) self.owed i1
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then ok (cont (iter1, self, out))
    else
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let (v1, self1) ← coordinator.Coordinator.owed_to self i3
      let out1 ← alloc.vec.Vec.push out (i2, v1)
      ok (cont (iter1, self1, out1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::rest]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.rest_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Coordinator × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8))))
  := do
  loop
    (fun (iter1, self1, out1) => coordinator.Coordinator.rest_loop.body all
      iter1 self1 out1)
    (iter, self, out)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::rest]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.rest
  (self : coordinator.Coordinator) :
  Result (coordinator.Letters × coordinator.Coordinator)
  := do
  let i ← coordinator.Coordinator.active self
  let all ← seed_engine.program.members i
  let (j, free) ←
    match self.job with
    | coordinator.Job.None => ok (coordinator.Job.None, true)
    | coordinator.Job.Salts _ _ => ok (self.job, false)
    | coordinator.Job.Batch _ => ok (self.job, false)
    | coordinator.Job.List _ => ok (self.job, false)
    | coordinator.Job.After _ _ => ok (self.job, false)
    | coordinator.Job.Trial _ => ok (self.job, false)
    | coordinator.Job.Exhibit _ => ok (self.job, false)
  let i1 ← if free
           then ok (alloc.vec.Vec.len all)
           else ok 0#usize
  let (self1, out) ←
    coordinator.Coordinator.rest_loop { start := 0#usize, «end» := i1 }
      { self with job := j } all (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec
      Std.U8)))
  let i2 ← lift (UScalar.cast_fromBool .U64 free)
  let i3 ← self1.number + i2
  ok ({ number := i3, «to» := out }, { self1 with number := i3 })

/-- [frazil_robust::coordinator::sorted]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.sorted_loop.body
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (riding : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) (Std.Usize ×
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (count, riding))
  | some k =>
    let (i, _) ← Slice.index_usize parts k
    let b ← letter.answered i
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1, riding))
    else
      let p ← Slice.index_usize parts k
      let p1 ← (BuiltinClone (Std.U8 × (alloc.vec.Vec Std.U8))).clone p
      let riding1 ← alloc.vec.Vec.push riding p1
      ok (cont (iter1, count, riding1))

/-- [frazil_robust::coordinator::sorted]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.sorted_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8))) (count : Std.Usize)
  (riding : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))) :
  Result (Std.Usize × (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, count1, riding1) => coordinator.sorted_loop.body parts iter1
      count1 riding1)
    (iter, count, riding)

/-- [frazil_robust::coordinator::sorted]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.sorted
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8))) :
  Result (Std.Usize × (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  := do
  let i := Slice.len parts
  coordinator.sorted_loop { start := 0#usize, «end» := i } parts 0#usize
    (alloc.vec.Vec.new (Std.U8 × (alloc.vec.Vec Std.U8)))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::letter]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.letter
  (self : coordinator.Coordinator) (j : Std.Usize) (kind : Std.U8)
  (body : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × coordinator.Coordinator)
  := do
  let (v, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) self.again j
  let (parts, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Std.U8 ×
      (alloc.vec.Vec Std.U8))) v
  let (v2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) self.owed j
  let (parts1, v3) ← alloc.vec.Vec.append Global parts v2
  let i := alloc.vec.Vec.len parts1
  let i1 ← letter.MOST_PARTS - 1#usize
  let room ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let (v4, parts2) ←
    alloc.vec.Vec.split_off core.core.clone.CloneGlobal parts1 room
  let v5 := index_mut_back1 v3
  let (_, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) v5 j
  let parts3 ← alloc.vec.Vec.push parts2 (kind, body)
  let s := alloc.vec.Vec.deref parts3
  let (i2, v6) ← coordinator.sorted s
  let (_, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.counted j
  let (_, index_mut_back4) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) self.riding j
  let s1 := alloc.vec.Vec.deref parts3
  let v7 ← letter.seal s1
  let v8 := index_mut_back2 v4
  let v9 := index_mut_back3 i2
  let v10 := index_mut_back4 v6
  let v11 := index_mut_back v1
  ok (v7, { self with owed := v8, counted := v9, riding := v10, again := v11 })

/-- [frazil_robust::coordinator::body_for]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.body_for
  (bodies : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i1 := Slice.len bodies
  let i2 ← if i1 = 1#usize
           then ok 0#usize
           else ok i
  let v ← Slice.index_usize bodies i2
  alloc.vec.CloneVec.clone core.clone.CloneU8 v

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::send]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.send_loop.body
  (kind : Std.U8) (bodies : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8)))) (coordinator.Coordinator × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let v ← coordinator.body_for bodies i
    let (v1, self1) ← coordinator.Coordinator.letter self i2 kind v
    let out1 ← alloc.vec.Vec.push out (i1, v1)
    ok (cont (iter1, self1, out1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::send]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.send_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (kind : Std.U8) (bodies : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Coordinator × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8))))
  := do
  loop
    (fun (iter1, self1, out1) => coordinator.Coordinator.send_loop.body kind
      bodies all iter1 self1 out1)
    (iter, self, out)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::send]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.send
  (self : coordinator.Coordinator) (job : coordinator.Job) («to» : Std.U32)
  (kind : Std.U8) (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let all ← seed_engine.program.members «to»
  let i := alloc.vec.Vec.len all
  let (self1, out) ←
    coordinator.Coordinator.send_loop { start := 0#usize, «end» := i } self
      kind bodies all (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec Std.U8)))
  let i1 ← self1.number + 1#u64
  let i2 ← lift (self1.written ||| «to»)
  ok (coordinator.Turn.Send { number := i1, «to» := out },
    { self1 with number := i1, asked := «to», written := i2, job })

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::pick]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.pick_loop.body
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let i2 ← 1#u32 <<< i1
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::pick]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.pick_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.pick_loop.body all iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::pick]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.pick
  (self : coordinator.Coordinator) (among : Std.U32) : Result Std.U32 := do
  let i ← lift (among &&& self.choice.signers)
  let all ← seed_engine.program.members i
  let i1 ← lift (~~~ self.choice.signers)
  let i2 ← lift (among &&& i1)
  let v ← seed_engine.program.members i2
  let s := alloc.vec.Vec.deref v
  let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize all s
  let i3 := alloc.vec.Vec.len all1
  let i4 ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize self.group.profile.t i3
  coordinator.Coordinator.pick_loop { start := 0#usize, «end» := i4 } all1
    0#u32

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::usable]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.usable_loop.body
  (g : frazil.key.Group) (t : seed_engine.keys.Terms)
  (r : seed_engine.firm.claims.Roster) (ot : moulin_core.pick.OffsetTable)
  (pk : mldsa.verify.PublicKey) (s : frazil.coordinator.Schedule)
  (p : ((zeroize.Zeroizing (Array Std.U8 32#usize)) × Std.U64)) (b : Bool)
  (i : Std.U32) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32))
  (a : Array (alloc.vec.Vec frazil.view.Name) 3#usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (i1 : Std.U64) (i2 : Std.U32) (v4 : alloc.vec.Vec Std.Usize) (i3 : Std.U32)
  (j : coordinator.Job)
  (o : Option (coordinator.run.Run × (alloc.vec.Vec (Option (alloc.vec.Vec
  Std.U8))))) (o1 : Option (Array Std.U8 64#usize)) (b1 : Bool)
  (v5 : alloc.vec.Vec coordinator.trial.Exhibit)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (c : coordinator.Choice)
  (v8 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (c1 : coordinator.Counts) (kind : Std.Usize) (signers : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec frazil.view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.view.Name)) (alloc.vec.Vec frazil.view.Name))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some i4 =>
    let v9 ← Array.index_usize a kind
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.view.Name) v9 i4
    let i5 ←
      coordinator.Coordinator.left
        {
          group := g,
          terms := t,
          roster := r,
          table := ot,
          verifier := pk,
          schedule := s,
          coins := p,
          broken := b,
          named := i,
          late := v,
          stays := v1,
          batches := v2,
          free := a,
          owed := v3,
          number := i1,
          asked := i2,
          counted := v4,
          written := i3,
          job := j,
          beside := o,
          task := o1,
          signing := b1,
          docket := v5,
          riding := v6,
          again := v7,
          choice := c,
          certificates := v8,
          counts := c1
        } n
    let i6 ← lift (~~~ i5)
    let i7 ← lift (signers &&& i6)
    if i7 = 0#u32
    then
      let v10 ← Array.index_usize a kind
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          frazil.view.Name) v10 i4
      let out1 ← alloc.vec.Vec.push out n1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::usable]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.usable_loop
  (iter : core.ops.range.Range Std.Usize) (g : frazil.key.Group)
  (t : seed_engine.keys.Terms) (r : seed_engine.firm.claims.Roster)
  (ot : moulin_core.pick.OffsetTable) (pk : mldsa.verify.PublicKey)
  (s : frazil.coordinator.Schedule)
  (p : ((zeroize.Zeroizing (Array Std.U8 32#usize)) × Std.U64)) (b : Bool)
  (i : Std.U32) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32))
  (a : Array (alloc.vec.Vec frazil.view.Name) 3#usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (i1 : Std.U64) (i2 : Std.U32) (v4 : alloc.vec.Vec Std.Usize) (i3 : Std.U32)
  (j : coordinator.Job)
  (o : Option (coordinator.run.Run × (alloc.vec.Vec (Option (alloc.vec.Vec
  Std.U8))))) (o1 : Option (Array Std.U8 64#usize)) (b1 : Bool)
  (v5 : alloc.vec.Vec coordinator.trial.Exhibit)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (c : coordinator.Choice)
  (v8 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (c1 : coordinator.Counts) (kind : Std.Usize) (signers : Std.U32)
  (out : alloc.vec.Vec frazil.view.Name) :
  Result (alloc.vec.Vec frazil.view.Name)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.usable_loop.body g t r ot pk
      s p b i v v1 v2 a v3 i1 i2 v4 i3 j o o1 b1 v5 v6 v7 c v8 c1 kind signers
      iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::usable]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.usable
  (self : coordinator.Coordinator) (kind : Std.Usize) (signers : Std.U32) :
  Result (alloc.vec.Vec frazil.view.Name)
  := do
  let v ← Array.index_usize self.free kind
  let i := alloc.vec.Vec.len v
  coordinator.Coordinator.usable_loop { start := 0#usize, «end» := i }
    self.group self.terms self.roster self.table self.verifier self.schedule
    self.coins self.broken self.named self.late self.stays self.batches
    self.free self.owed self.number self.asked self.counted self.written
    self.job self.beside self.task self.signing self.docket self.riding
    self.again self.choice self.certificates self.counts kind signers
    (alloc.vec.Vec.new frazil.view.Name)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::stored]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.stored
  (self : coordinator.Coordinator) («name» : frazil.view.Name) :
  Result (Option watch.Stored)
  := do
  let b ← coordinator.Coordinator.find self «name».batch
  let i := alloc.vec.Vec.len self.batches
  if b < i
  then
    let (s, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (watch.Stored
        × Std.Usize × Std.U32)) self.batches b
    ok (some s)
  else ok none

/-- [frazil_robust::coordinator::led]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.led
  (first : Std.U8) (rest : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ first ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret rest

/-- [frazil_robust::coordinator::holds]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.holds_loop.body
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8))) (kind : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (i, _) ← Slice.index_usize parts k
    ok (cont (iter1, out || (i = kind)))

/-- [frazil_robust::coordinator::holds]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.holds_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8))) (kind : Std.U8)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.holds_loop.body parts kind iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::holds]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.holds
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8))) (kind : Std.U8) :
  Result Bool
  := do
  let i := Slice.len parts
  coordinator.holds_loop { start := 0#usize, «end» := i } parts kind false

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::owe_abandon]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.owe_abandon_loop.body
  («to» : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i ← «to» >>> j
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) v j
      let s := alloc.vec.Vec.deref v1
      let b ← coordinator.holds s letter.ABANDON
      if b
      then ok (cont (iter1, v))
      else
        let (v2, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) v j
        let v3 ←
          alloc.vec.Vec.push v2 (letter.ABANDON, alloc.vec.Vec.new Std.U8)
        let v4 := index_mut_back v3
        ok (cont (iter1, v4))
    else ok (cont (iter1, v))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::owe_abandon]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.owe_abandon_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  («to» : Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.owe_abandon_loop.body «to»
      iter1 v1)
    (iter, v)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::owe_abandon]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.owe_abandon
  (self : coordinator.Coordinator) («to» : Std.U32) :
  Result coordinator.Coordinator
  := do
  let i := alloc.vec.Vec.len self.owed
  let v ←
    coordinator.Coordinator.owe_abandon_loop { start := 0#usize, «end» := i }
      self.owed «to»
  ok { self with owed := v }

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::attempt]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.attempt
  (self : coordinator.Coordinator) («name» : frazil.view.Name) :
  Result (Option watch.Kept)
  := do
  let o ← coordinator.Coordinator.stored self «name»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        watch.Kept)) val.attempts «name».index
    core.option.Option.as_ref o1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      watch.Kept residual

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::draw]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.draw
  (self : coordinator.Coordinator) (on : Slice Std.U8) :
  Result ((Array Std.U8 32#usize) × coordinator.Coordinator)
  := do
  let (z, i) := self.coins
  let i1 ← i + 1#u64
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let a1 ← lift (core.num.U64.to_le_bytes i1)
  let s ← lift (Array.to_slice a1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, on ]))
  let a2 ← seed_engine.hash.short a (Rust.toStr "frazil-robust/coins") s1
  ok (a2, { self with coins := (z, i1) })

/-- [frazil_robust::coordinator::{impl core::clone::Clone for frazil_robust::coordinator::Counts}::clone]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Counts.Insts.CoreCloneClone.clone
  (self : coordinator.Counts) : Result coordinator.Counts := do
  ok self

/-- Trait implementation: [frazil_robust::coordinator::{impl core::clone::Clone for frazil_robust::coordinator::Counts}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Counts.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Counts := {
  clone := coordinator.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::coordinator::{impl core::marker::Copy for frazil_robust::coordinator::Counts}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Counts.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Counts := {
  cloneInst := coordinator.Counts.Insts.CoreCloneClone
}

/-- [frazil_robust::coordinator::{impl core::default::Default for frazil_robust::coordinator::Counts}::default]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Counts.Insts.CoreDefaultDefault.default
  : Result coordinator.Counts := do
  let a ← core.default.DefaultArray.default 3#usize core.default.DefaultU64
  ok
    {
      lists := (core.default.DefaultU64.default),
      masked := (core.default.DefaultU64.default),
      bodies := (core.default.DefaultU64.default),
      tested := (core.default.DefaultU64.default),
      passed := (core.default.DefaultU64.default),
      refused := (core.default.DefaultU64.default),
      spent := a,
      disputes := (core.default.DefaultU64.default),
      trials := (core.default.DefaultU64.default),
      events := (core.default.DefaultU64.default),
      lost := (core.default.DefaultU64.default)
    }

/-- Trait implementation: [frazil_robust::coordinator::{impl core::default::Default for frazil_robust::coordinator::Counts}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Counts.Insts.CoreDefaultDefault : core.default.Default
  coordinator.Counts := {
  default := coordinator.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil_robust::coordinator::{impl core::marker::StructuralPartialEq for frazil_robust::coordinator::Counts}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Counts := {
}

/-- [frazil_robust::coordinator::{impl core::cmp::PartialEq<frazil_robust::coordinator::Counts> for frazil_robust::coordinator::Counts}::eq]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : coordinator.Counts) (other : coordinator.Counts) : Result Bool := do
  if self.lists = other.lists
  then
    if self.masked = other.masked
    then
      if self.bodies = other.bodies
      then
        if self.tested = other.tested
        then
          if self.passed = other.passed
          then
            if self.refused = other.refused
            then
              if self.disputes = other.disputes
              then
                if self.trials = other.trials
                then
                  if self.events = other.events
                  then
                    if self.lost = other.lost
                    then
                      core.array.equality.PartialEqArray.eq
                        core.cmp.PartialEqU64 self.spent other.spent
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::coordinator::{impl core::cmp::PartialEq<frazil_robust::coordinator::Counts> for frazil_robust::coordinator::Counts}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Counts.Insts.CoreCmpPartialEqCounts : core.cmp.PartialEq
  coordinator.Counts coordinator.Counts := {
  eq := coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [frazil_robust::coordinator::{impl core::cmp::Eq for frazil_robust::coordinator::Counts}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::coordinator::{impl core::cmp::Eq for frazil_robust::coordinator::Counts}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Counts.Insts.CoreCmpEq : core.cmp.Eq coordinator.Counts := {
  partialEqInst := coordinator.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq :=
    coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_robust::coordinator::{impl core::clone::Clone for frazil_robust::coordinator::Choice}::clone]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Choice.Insts.CoreCloneClone.clone
  (self : coordinator.Choice) : Result coordinator.Choice := do
  ok self

/-- Trait implementation: [frazil_robust::coordinator::{impl core::clone::Clone for frazil_robust::coordinator::Choice}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Choice.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Choice := {
  clone := coordinator.Choice.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::coordinator::{impl core::marker::Copy for frazil_robust::coordinator::Choice}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Choice.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Choice := {
  cloneInst := coordinator.Choice.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_robust::coordinator::{impl core::marker::StructuralPartialEq for frazil_robust::coordinator::Choice}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Choice.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Choice := {
}

/-- [frazil_robust::coordinator::{impl core::cmp::PartialEq<frazil_robust::coordinator::Choice> for frazil_robust::coordinator::Choice}::eq]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Choice.Insts.CoreCmpPartialEqChoice.eq
  (self : coordinator.Choice) (other : coordinator.Choice) : Result Bool := do
  if self.certify = other.certify
  then
    if self.preparers = other.preparers
    then
      if self.signers = other.signers
      then ok (self.audited = other.audited)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::coordinator::{impl core::cmp::PartialEq<frazil_robust::coordinator::Choice> for frazil_robust::coordinator::Choice}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Choice.Insts.CoreCmpPartialEqChoice : core.cmp.PartialEq
  coordinator.Choice coordinator.Choice := {
  eq := coordinator.Choice.Insts.CoreCmpPartialEqChoice.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Choice.Insts.CoreCmpPartialEqChoice
}

/-- [frazil_robust::coordinator::{impl core::cmp::Eq for frazil_robust::coordinator::Choice}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Choice.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Choice) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::coordinator::{impl core::cmp::Eq for frazil_robust::coordinator::Choice}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Choice.Insts.CoreCmpEq : core.cmp.Eq coordinator.Choice := {
  partialEqInst := coordinator.Choice.Insts.CoreCmpPartialEqChoice
  assert_fields_are_eq :=
    coordinator.Choice.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_robust::coordinator::{impl core::clone::Clone for frazil_robust::coordinator::Blame}::clone]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Blame.Insts.CoreCloneClone.clone
  (self : coordinator.Blame) : Result coordinator.Blame := do
  ok self

/-- Trait implementation: [frazil_robust::coordinator::{impl core::clone::Clone for frazil_robust::coordinator::Blame}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Blame.Insts.CoreCloneClone : core.clone.Clone coordinator.Blame
  := {
  clone := coordinator.Blame.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::coordinator::{impl core::marker::Copy for frazil_robust::coordinator::Blame}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Blame.Insts.CoreMarkerCopy : core.marker.Copy coordinator.Blame
  := {
  cloneInst := coordinator.Blame.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_robust::coordinator::{impl core::default::Default for frazil_robust::coordinator::Blame}]
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.Blame.Insts.CoreDefaultDefault : core.default.Default
  coordinator.Blame := {
  default := coordinator.Blame.Insts.CoreDefaultDefault.default
}

end frazil_robust
