-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.SwapRemove
import Rust.Std.Extra.VecClear
import Rust.YedomaEngine.Funs.AllocSrcVecMod
import Rust.YedomaEngine.Funs.Batch
import Rust.YedomaEngine.Funs.Give
import Rust.YedomaEngine.Funs.Party
import Rust.YedomaEngine.Funs.Sign
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::coordinator::{impl core::clone::Clone for yedoma::coordinator::Known}::clone]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Known.Insts.CoreCloneClone.clone
  (self : coordinator.Known) : Result coordinator.Known := do
  ok self

/-- Trait implementation: [yedoma::coordinator::{impl core::clone::Clone for yedoma::coordinator::Known}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Known.Insts.CoreCloneClone : core.clone.Clone coordinator.Known
  := {
  clone := coordinator.Known.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::coordinator::{impl core::marker::Copy for yedoma::coordinator::Known}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Known.Insts.CoreMarkerCopy : core.marker.Copy coordinator.Known
  := {
  cloneInst := coordinator.Known.Insts.CoreCloneClone
}

/-- [yedoma::coordinator::{impl core::clone::Clone for yedoma::coordinator::Ready}::clone]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Ready.Insts.CoreCloneClone.clone
  (self : coordinator.Ready) : Result coordinator.Ready := do
  ok self

/-- Trait implementation: [yedoma::coordinator::{impl core::clone::Clone for yedoma::coordinator::Ready}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Ready.Insts.CoreCloneClone : core.clone.Clone coordinator.Ready
  := {
  clone := coordinator.Ready.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::coordinator::{impl core::marker::Copy for yedoma::coordinator::Ready}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Ready.Insts.CoreMarkerCopy : core.marker.Copy coordinator.Ready
  := {
  cloneInst := coordinator.Ready.Insts.CoreCloneClone
}

/-- [yedoma::coordinator::{impl core::clone::Clone for yedoma::coordinator::Counts}::clone]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Counts.Insts.CoreCloneClone.clone
  (self : coordinator.Counts) : Result coordinator.Counts := do
  ok self

/-- Trait implementation: [yedoma::coordinator::{impl core::clone::Clone for yedoma::coordinator::Counts}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Counts.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Counts := {
  clone := coordinator.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::coordinator::{impl core::marker::Copy for yedoma::coordinator::Counts}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Counts.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Counts := {
  cloneInst := coordinator.Counts.Insts.CoreCloneClone
}

/-- [yedoma::coordinator::{impl core::default::Default for yedoma::coordinator::Counts}::default]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Counts.Insts.CoreDefaultDefault.default
  : Result coordinator.Counts := do
  ok
    {
      runs := (core.default.DefaultU64.default),
      started := (core.default.DefaultU64.default),
      kept := (core.default.DefaultU64.default),
      gates := (core.default.DefaultU64.default),
      bands := (core.default.DefaultU64.default),
      released := (core.default.DefaultU64.default),
      void := (core.default.DefaultU64.default)
    }

/-- Trait implementation: [yedoma::coordinator::{impl core::default::Default for yedoma::coordinator::Counts}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Counts.Insts.CoreDefaultDefault : core.default.Default
  coordinator.Counts := {
  default := coordinator.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [yedoma::coordinator::{impl core::marker::StructuralPartialEq for yedoma::coordinator::Counts}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Counts := {
}

/-- [yedoma::coordinator::{impl core::cmp::PartialEq<yedoma::coordinator::Counts> for yedoma::coordinator::Counts}::eq]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : coordinator.Counts) (other : coordinator.Counts) : Result Bool := do
  if self.runs = other.runs
  then
    if self.started = other.started
    then
      if self.kept = other.kept
      then
        if self.gates = other.gates
        then
          if self.bands = other.bands
          then
            if self.released = other.released
            then ok (self.void = other.void)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [yedoma::coordinator::{impl core::cmp::PartialEq<yedoma::coordinator::Counts> for yedoma::coordinator::Counts}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Counts.Insts.CoreCmpPartialEqCounts : core.cmp.PartialEq
  coordinator.Counts coordinator.Counts := {
  eq := coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [yedoma::coordinator::{impl core::cmp::Eq for yedoma::coordinator::Counts}::assert_fields_are_eq]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::coordinator::{impl core::cmp::Eq for yedoma::coordinator::Counts}]
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Counts.Insts.CoreCmpEq : core.cmp.Eq coordinator.Counts := {
  partialEqInst := coordinator.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq :=
    coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::coordinator::least]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.least_loop.body
  (load : Slice Std.Usize) (turn : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← turn + i
    let i2 := Slice.len load
    let i3 ← i1 % i2
    let i4 ← Slice.index_usize load i3
    let i5 ← Slice.index_usize load out
    if i4 < i5
    then
      let i6 ← turn + i
      let i7 := Slice.len load
      let out1 ← i6 % i7
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [yedoma::coordinator::least]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.least_loop
  (iter : core.ops.range.Range Std.Usize) (load : Slice Std.Usize)
  (turn : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => coordinator.least_loop.body load turn iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::least]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.least
  (load : Slice Std.Usize) (turn : Std.Usize) : Result Std.Usize := do
  let i := Slice.len load
  let out ← turn % i
  let i1 := Slice.len load
  coordinator.least_loop { start := 0#usize, «end» := i1 } load turn out

/-- [yedoma::coordinator::lesser]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.lesser (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if a < b
  then ok a
  else ok b

/-- [yedoma::coordinator::whole]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.whole
  (n : Std.Usize) (step : Std.Usize) : Result Std.Usize := do
  let i ← core.num.Usize.div_ceil n step
  i * step

/-- [yedoma::coordinator::total]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.total_loop.body
  (list : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize list i
    let out1 ← out + i1
    ok (cont (iter1, out1))

/-- [yedoma::coordinator::total]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.total_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => coordinator.total_loop.body list iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::total]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.total (list : Slice Std.Usize) : Result Std.Usize := do
  let i := Slice.len list
  coordinator.total_loop { start := 0#usize, «end» := i } list 0#usize

/-- [yedoma::coordinator::served]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.served_loop.body
  (free : Array (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) 2#usize)
  (ahead : Bool) (most : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (load : alloc.vec.Vec Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done load)
  | some c =>
    let both ←
      if ahead
      then
        do
        let v ← Array.index_usize free 0#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) v c
        let i := alloc.vec.Vec.len v1
        let v2 ← Array.index_usize free 1#usize
        let v3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) v2 c
        let i1 := alloc.vec.Vec.len v3
        coordinator.lesser i i1
      else
        do
        let v ← Array.index_usize free 0#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) v c
        ok (alloc.vec.Vec.len v1)
    let i ← coordinator.lesser both most
    let i1 ← size - sum
    let i2 ← coordinator.lesser i i1
    let load1 ← alloc.vec.Vec.push load i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        load1 c
    let sum1 ← sum + i3
    ok (cont (iter1, load1, sum1))

/-- [yedoma::coordinator::served]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.served_loop
  (iter : core.ops.range.Range Std.Usize)
  (free : Array (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) 2#usize)
  (ahead : Bool) (most : Std.Usize) (size : Std.Usize)
  (load : alloc.vec.Vec Std.Usize) (sum : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, load1, sum1) => coordinator.served_loop.body free ahead most
      size iter1 load1 sum1)
    (iter, load, sum)

/-- [yedoma::coordinator::served]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.served
  (free : Array (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) 2#usize)
  (ahead : Bool) (most : Std.Usize) (size : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let v ← Array.index_usize free 0#usize
  let i := alloc.vec.Vec.len v
  let load := alloc.vec.Vec.with_capacity Std.Usize i
  let v1 ← Array.index_usize free 0#usize
  let i1 := alloc.vec.Vec.len v1
  coordinator.served_loop { start := 0#usize, «end» := i1 } free ahead most
    size load 0#usize

/-- [yedoma::coordinator::gaps]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.gaps_loop.body
  (load : Slice Std.Usize) (free : Slice (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (new : alloc.vec.Vec Std.Usize)
  (left : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (new, left))
  | some c =>
    let i ← Slice.index_usize load c
    let v ← Slice.index_usize free c
    let i1 := alloc.vec.Vec.len v
    let i2 ← lift (core.num.Usize.saturating_sub i i1)
    let new1 ← alloc.vec.Vec.push new i2
    let v1 ← Slice.index_usize free c
    let i3 := alloc.vec.Vec.len v1
    let i4 ← Slice.index_usize load c
    let i5 ← lift (core.num.Usize.saturating_sub i3 i4)
    let left1 ← alloc.vec.Vec.push left i5
    ok (cont (iter1, new1, left1))

/-- [yedoma::coordinator::gaps]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.gaps_loop
  (iter : core.ops.range.Range Std.Usize) (load : Slice Std.Usize)
  (free : Slice (alloc.vec.Vec Std.Usize)) (new : alloc.vec.Vec Std.Usize)
  (left : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, new1, left1) => coordinator.gaps_loop.body load free iter1
      new1 left1)
    (iter, new, left)

/-- [yedoma::coordinator::gaps]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.gaps
  (load : Slice Std.Usize) (free : Slice (alloc.vec.Vec Std.Usize)) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  let i := Slice.len load
  let new := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len load
  let left := alloc.vec.Vec.with_capacity Std.Usize i1
  let i2 := Slice.len load
  coordinator.gaps_loop { start := 0#usize, «end» := i2 } load free new left

/-- [yedoma::coordinator::freed]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.freed_loop.body
  (load : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Slice.index_usize load c
    let i1 ← 2#usize * i
    let i2 ← i1 / 3#usize
    let out1 ← out + i2
    ok (cont (iter1, out1))

/-- [yedoma::coordinator::freed]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.freed_loop
  (iter : core.ops.range.Range Std.Usize) (load : Slice Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => coordinator.freed_loop.body load iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::freed]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.freed (load : Slice Std.Usize) : Result Std.Usize := do
  let i := Slice.len load
  coordinator.freed_loop { start := 0#usize, «end» := i } load 0#usize

/-- [yedoma::coordinator::take_salts]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.take_salts_loop.body
  (salts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × Bool) ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some i =>
    let v ← Slice.index_usize salts i
    let i1 := alloc.vec.Vec.len v
    if i1 = 64#usize
    then
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) out i
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let v1 ← Slice.index_usize salts i
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let a1 := to_slice_mut_back s2
      let out1 := index_mut_back a1
      ok (cont (iter1, out1, good))
    else ok (cont (iter1, out, false))

/-- [yedoma::coordinator::take_salts]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.take_salts_loop
  (iter : core.ops.range.Range Std.Usize)
  (salts : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => coordinator.take_salts_loop.body salts iter1
      out1 good1)
    (iter, out, good)

/-- [yedoma::coordinator::take_salts]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.take_salts
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize))
    seed_engine.Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len salts
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let i1 := Slice.len salts
  let (out1, good) ←
    coordinator.take_salts_loop { start := 0#usize, «end» := i1 } salts out
      true
  if good
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [yedoma::coordinator::listed]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.listed_loop.body
  (stale : Slice (items.Name × Std.U32)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, i1) ← Slice.index_usize stale i
    let i2 ← i1 >>> j
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let (n, _) ← Slice.index_usize stale i
      let out1 ← pool.put_short out n
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [yedoma::coordinator::listed]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.listed_loop
  (iter : core.ops.range.Range Std.Usize)
  (stale : Slice (items.Name × Std.U32)) (j : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.listed_loop.body stale j iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::listed]:
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.listed
  (stale : Slice (items.Name × Std.U32)) (count1 : Std.Usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  coordinator.listed_loop { start := 0#usize, «end» := count1 } stale j
    (alloc.vec.Vec.new Std.U8)

/-- [yedoma::coordinator::ahead_of]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.ahead_of_loop.body
  {T : Type} (new : Slice T) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := Slice.len new
    let i2 ← i1 - 1#usize
    let i3 ← i2 - i
    let t ← Slice.index_usize new i3
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [yedoma::coordinator::ahead_of]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.ahead_of_loop
  {T : Type} (iter : core.ops.range.Range Std.Usize) (new : Slice T)
  (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => coordinator.ahead_of_loop.body new iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::ahead_of]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.ahead_of
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (new : Slice T)
  (old : Slice T) :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len new
  let i1 := Slice.len old
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity T i2
  let i3 := Slice.len new
  let out1 ←
    coordinator.ahead_of_loop { start := 0#usize, «end» := i3 } new out
  alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out1 old

/-- [yedoma::coordinator::within]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.within
  («name» : items.Name) (batch1 : Option (Array Std.U8 64#usize)) :
  Result Bool
  := do
  match batch1 with
  | none => ok false
  | some batch2 =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 «name».batch
      batch2

/-- [yedoma::coordinator::any_within]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.any_within_loop.body
  (names : Slice items.Name) (batch1 : Option (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize names i
    let b ← coordinator.within n batch1
    ok (cont (iter1, out || b))

/-- [yedoma::coordinator::any_within]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.any_within_loop
  (iter : core.ops.range.Range Std.Usize) (names : Slice items.Name)
  (batch1 : Option (Array Std.U8 64#usize)) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.any_within_loop.body names batch1 iter1
      out1)
    (iter, out)

/-- [yedoma::coordinator::any_within]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.any_within
  (names : Slice items.Name) (batch1 : Option (Array Std.U8 64#usize)) :
  Result Bool
  := do
  let i := Slice.len names
  coordinator.any_within_loop { start := 0#usize, «end» := i } names batch1
    false

/-- [yedoma::coordinator::carries]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.carries_loop.body
  (carried : Slice (items.Name × profile.Kind)) (part : coordinator.Known)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (n, _) ← Slice.index_usize carried i
    let b ← items.Name.Insts.CoreCmpPartialEqName.eq n part.name
    let (_, k) ← Slice.index_usize carried i
    let b1 ← profile.Kind.Insts.CoreCmpPartialEqKind.eq k part.kind
    ok (cont (iter1, out || (b && b1)))

/-- [yedoma::coordinator::carries]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.carries_loop
  (iter : core.ops.range.Range Std.Usize)
  (carried : Slice (items.Name × profile.Kind)) (part : coordinator.Known)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.carries_loop.body carried part iter1
      out1)
    (iter, out)

/-- [yedoma::coordinator::carries]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.carries
  (carried : Slice (items.Name × profile.Kind)) (part : coordinator.Known) :
  Result Bool
  := do
  let i := Slice.len carried
  coordinator.carries_loop { start := 0#usize, «end» := i } carried part false

/-- [yedoma::coordinator::sized]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.sized_loop.body
  (all : Slice Std.Usize) (approvers : Std.U32)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let v ← Slice.index_usize answers j
    let i := alloc.vec.Vec.len v
    let i1 ← Slice.index_usize all j
    let i2 ← approvers >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← 32#usize * i4
    let i6 := Slice.len all
    let i7 ← i6 - 1#usize
    let i8 ← i5 * i7
    ok (cont (iter1, good && (i = i8)))

/-- [yedoma::coordinator::sized]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.sized_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (approvers : Std.U32) (answers : Slice (alloc.vec.Vec Std.U8)) (good : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => coordinator.sized_loop.body all approvers answers
      iter1 good1)
    (iter, good)

/-- [yedoma::coordinator::sized]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.sized
  (all : Slice Std.Usize) (approvers : Std.U32)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i := Slice.len all
  coordinator.sized_loop { start := 0#usize, «end» := i } all approvers answers
    true

/-- [yedoma::coordinator::add_macs]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.add_macs_loop.body
  (j : Std.Usize) (answer : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← Slice.index_usize answer b
    let i1 ← b / 32#usize
    let i2 ← b / 32#usize
    let i3 ← lift (UScalar.cast_fromBool .Usize (i2 >= j))
    let i4 ← i1 + i3
    let (v, index_mut_back) ← Slice.index_mut_usize out i4
    let i5 ← b % 32#usize
    let (i6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        i5
    let i7 ← lift (i6 ^^^ i)
    let v1 := index_mut_back1 i7
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [yedoma::coordinator::add_macs]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.add_macs_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (j : Std.Usize) (answer : Slice Std.U8) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.add_macs_loop.body j answer iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::add_macs]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.add_macs
  (out : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize) (answer : Slice Std.U8)
  :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len answer
  coordinator.add_macs_loop { start := 0#usize, «end» := i } out j answer

/-- [yedoma::coordinator::marked]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.marked_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize replies i
    let i1 := alloc.vec.Vec.len v
    let i2 ← 1#usize + i1
    let one := alloc.vec.Vec.with_capacity Std.U8 i2
    let one1 ← alloc.vec.Vec.push one party.REPLY
    let v1 ← Slice.index_usize replies i
    let s := alloc.vec.Vec.deref v1
    let one2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 one1 s
    let out1 ← alloc.vec.Vec.push out one2
    ok (cont (iter1, out1))

/-- [yedoma::coordinator::marked]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.marked_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.marked_loop.body replies iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::marked]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.marked
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len replies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len replies
  coordinator.marked_loop { start := 0#usize, «end» := i1 } replies out

/-- [yedoma::coordinator::fit]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.fit
  (p : profile.Profile) (preparers : Std.U32) (online : Std.U32)
  (approvers : Std.U32) :
  Result Bool
  := do
  let i ← core.num.U32.count_ones online
  let i1 ← lift (UScalar.cast .Usize i)
  let sizes : Bool ←
    if i1 = p.t
    then
      do
      let i2 ← core.num.U32.count_ones approvers
      let i3 ← lift (UScalar.cast .Usize i2)
      ok (i3 = p.approvers)
    else ok false
  if sizes
  then
    let i2 ← lift (~~~ preparers)
    let i3 ← lift (online &&& i2)
    if i3 = 0#u32
    then
      let i4 ← lift (~~~ online)
      let i5 ← lift (approvers &&& i4)
      ok (i5 = 0#u32)
    else ok false
  else ok false

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::new]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.new
  (group : key.Group) (terms : seed_engine.keys.Terms)
  (setup : Array Std.U8 64#usize) (preparers : Std.U32) (online : Std.U32)
  (approvers : Std.U32) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  let s := alloc.vec.Vec.deref group.pk
  let key1 ←
    mldsa.verify.PublicKey.with_matrix mldsa.params.Set.MlDsa65 s group.a
      group.tr
  match key1 with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some key2 =>
    let i ← core.num.U32.count_ones preparers
    let i1 ← lift (UScalar.cast .Usize i)
    let sets : Bool ←
      if i1 = group.profile.m
      then coordinator.fit group.profile preparers online approvers
      else ok false
    let b ← profile.Profile.valid group.profile
    if b
    then
      let b1 ← profile.Profile.fits group.profile terms
      if b1
      then
        if sets
        then
          let i2 ← preparers >>> group.profile.n
          if i2 != 0#u32
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let g ← key.Group.Insts.CoreCloneClone.clone group
            let c ← coordinator.Counts.Insts.CoreDefaultDefault.default
            ok (core.result.Result.Ok
              {
                group := g,
                key := key2,
                terms,
                setup,
                limits := rule.Limits.ALL,
                preparers,
                parts := (alloc.vec.Vec.new coordinator.Known),
                gates := (alloc.vec.Vec.new items.Name),
                ready := (alloc.vec.Vec.new coordinator.Ready),
                stale := (alloc.vec.Vec.new (items.Name × Std.U32)),
                asked := 0#usize,
                ended := none,
                work := none,
                message := none,
                live := none,
                approved := none,
                turn := 0#usize,
                online,
                approvers,
                at_once := 1#usize,
                ahead := false,
                counts := c
              })
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::sets]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.sets
  (self : coordinator.Coordinator) : Result (Std.U32 × Std.U32) := do
  ok (self.online, self.approvers)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::choose]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.choose
  (self : coordinator.Coordinator) (online : Std.U32) (approvers : Std.U32) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.parts
  let i1 := alloc.vec.Vec.len self.gates
  let i2 ← i + i1
  let i3 := alloc.vec.Vec.len self.ready
  let held ← i2 + i3
  let b ← coordinator.fit self.group.profile self.preparers online approvers
  let b1 := core.option.Option.is_some self.live
  let b2 := core.option.Option.is_some self.work
  if (((¬ b) || ((self.group.profile.fixed && (online != self.online)) && (held
    > 0#usize))) || b1) || b2
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    ok (core.result.Result.Ok (),
      { self with approved := none, online, approvers })

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::ask]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.ask_loop.body
  (v : alloc.vec.Vec (items.Name × Std.U32)) (i : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let s := alloc.vec.Vec.deref v
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    let v1 ← coordinator.listed s i i1
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::ask]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.ask_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (items.Name × Std.U32)) (i : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.ask_loop.body v i all iter1
      out1)
    (iter, out)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::ask]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.ask
  (self : coordinator.Coordinator) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let all ← seed_engine.program.members self.preparers
  let i := alloc.vec.Vec.len self.stale
  let i1 ← coordinator.lesser i party.MOST_DROPPED
  let i2 := alloc.vec.Vec.len all
  let out ←
    coordinator.Coordinator.ask_loop { start := 0#usize, «end» := i2 }
      self.stale i1 all (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  ok (out, { self with asked := i1, ended := none })

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::classes]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.classes
  (self : coordinator.Coordinator) : Result (Std.Usize × Bool) := do
  let c ← profile.Profile.code self.group.profile
  match c with
  | profile.Code.Leaders _ => ok (self.group.profile.m, true)
  | profile.Code.Circulant _ => ok (self.group.profile.slots, false)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::free]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.free_loop.body
  (v : alloc.vec.Vec coordinator.Known) (kind : profile.Kind) (leaders : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let part ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) v i
    let «class» ← if leaders
                  then ok part.new.turn
                  else ok part.new.slot
    let b ← profile.Kind.Insts.CoreCmpPartialEqKind.eq part.kind kind
    if b
    then
      let b1 ←
        pool.State.Insts.CoreCmpPartialEqState.eq part.state pool.State.Free
      if b1
      then
        let (v1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) out «class»
        let v2 ← alloc.vec.Vec.push v1 i
        let out1 := index_mut_back v2
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::free]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.free_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Known)
  (kind : profile.Kind) (leaders : Bool)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.free_loop.body v kind leaders
      iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::free]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.free
  (self : coordinator.Coordinator) (kind : profile.Kind) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  let (classes, leaders) ← coordinator.Coordinator.classes self
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize)
      (alloc.vec.Vec.new Std.Usize) classes
  let i := alloc.vec.Vec.len self.parts
  coordinator.Coordinator.free_loop { start := 0#usize, «end» := i } 
    self.parts kind leaders out

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::spread]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.spread_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (load : Slice Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (Slice Std.Usize)) (coordinator.Coordinator ×
    (Slice Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, load))
  | some _ =>
    let c ← coordinator.least load self.turn
    let i ← Slice.index_usize load c
    let i1 ← i + 1#usize
    let s ← Slice.update load c i1
    let i2 ← c + 1#usize
    ok (cont (iter1, { self with turn := i2 }, s))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::spread]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.spread_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (load : Slice Std.Usize) :
  Result (coordinator.Coordinator × (Slice Std.Usize))
  := do
  loop
    (fun (iter1, self1, load1) => coordinator.Coordinator.spread_loop.body
      iter1 self1 load1)
    (iter, self, load)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::spread]:
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Coordinator.spread
  (self : coordinator.Coordinator) (load : Slice Std.Usize)
  (count1 : Std.Usize) :
  Result (coordinator.Coordinator × (Slice Std.Usize))
  := do
  coordinator.Coordinator.spread_loop { start := 0#usize, «end» := count1 }
    self load

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::loads]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.loads
  (self : coordinator.Coordinator) (size : Std.Usize)
  (free : Array (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) 2#usize)
  (ahead : Bool) :
  Result ((alloc.vec.Vec Std.Usize) × coordinator.Coordinator)
  := do
  let (classes, leaders) ← coordinator.Coordinator.classes self
  let (self1, most) ←
    if leaders
    then ok (self, size)
    else do
         let most1 ← size / self.group.profile.slots
         ok (self, most1)
  let load ← coordinator.served free ahead most size
  let load1 ←
    if ahead
    then
      if leaders
      then ok load
      else
        do
        let s := alloc.vec.Vec.deref load
        let i ← coordinator.least s 0#usize
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            load i
        alloc.vec.from_elem core.clone.CloneUsize i1 classes
    else ok load
  if ahead
  then ok (load1, self1)
  else
    let s := alloc.vec.Vec.deref load1
    let i ← coordinator.total s
    let more ← size - i
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut load1)
    let (self2, s2) ← coordinator.Coordinator.spread self1 s1 more
    let load2 := deref_mut_back s2
    ok (load2, self2)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::parts_for]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.parts_for_loop.body
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (new : alloc.vec.Vec Std.Usize) (left : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize)) (Std.Usize ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, new))
  | some _ =>
    let s := alloc.vec.Vec.deref left
    let c ← coordinator.least s i
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        left c
    let i2 ← i1 + 1#usize
    let (i3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        new c
    let i4 ← i3 + 1#usize
    let i5 ← c + 1#usize
    let new1 := index_mut_back1 i4
    let left1 := index_mut_back i2
    ok (cont (iter1, i5, new1, left1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::parts_for]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.parts_for_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (new : alloc.vec.Vec Std.Usize) (left : alloc.vec.Vec Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, i1, new1, left1) =>
      coordinator.Coordinator.parts_for_loop.body iter1 i1 new1 left1)
    (iter, i, new, left)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::parts_for]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.parts_for
  (self : coordinator.Coordinator) (size : Std.Usize) (load : Slice Std.Usize)
  (free : Slice (alloc.vec.Vec Std.Usize)) (ahead : Bool) (side : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × coordinator.Coordinator)
  := do
  let (new, left) ← coordinator.gaps load free
  let s := alloc.vec.Vec.deref new
  let count1 ← coordinator.total s
  let s1 := alloc.vec.Vec.deref left
  let i ← coordinator.total s1
  let i1 ← 1#usize - side
  let i2 ← coordinator.freed load
  let i3 ← i1 * i2
  let «have» ← i + i3
  let goal ←
    if ahead
    then
      do
      let i4 ← 1#usize - side
      let i5 := Slice.len load
      let i6 ← i4 * i5
      let i7 ← size + i6
      ok (core.num.Usize.saturating_sub i7 «have»)
    else ok count1
  let i4 ← coordinator.whole goal self.group.profile.slots
  let i5 ← profile.MOST / self.group.profile.slots
  let i6 ← i5 * self.group.profile.slots
  let i7 ← coordinator.lesser i4 i6
  let (i8, new1) ←
    coordinator.Coordinator.parts_for_loop { start := count1, «end» := i7 }
      self.turn new left
  ok (new1, { self with turn := i8 })

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::shares]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.shares
  (self : coordinator.Coordinator) (size : Std.Usize)
  (free : Array (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) 2#usize)
  (ahead : Bool) :
  Result (((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)) × coordinator.Coordinator)
  := do
  let (load, self1) ← coordinator.Coordinator.loads self size free ahead
  let s := alloc.vec.Vec.deref load
  let v ← Array.index_usize free 0#usize
  let s1 := alloc.vec.Vec.deref v
  let (kept, self2) ←
    coordinator.Coordinator.parts_for self1 size s s1 ahead 0#usize
  let s2 := alloc.vec.Vec.deref load
  let v1 ← Array.index_usize free 1#usize
  let s3 := alloc.vec.Vec.deref v1
  let (fresh, self3) ←
    coordinator.Coordinator.parts_for self2 size s2 s3 ahead 1#usize
  ok ((load, kept, fresh), self3)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::pick]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.pick
  (self : coordinator.Coordinator) (free : Slice Std.Usize) (i : Std.Usize)
  (first : Std.Usize) :
  Result (items.Named × coordinator.Coordinator)
  := do
  let i1 := Slice.len free
  if i < i1
  then
    let i2 ← Slice.index_usize free i
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) self.parts i2
    let v := index_mut_back { k with state := pool.State.Locked }
    let i3 ← Slice.index_usize free i
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) v i3
    ok (items.Named.Carried k1.name, { self with parts := v })
  else
    let i2 ← first + i
    let i3 := Slice.len free
    let i4 ← i2 - i3
    ok (items.Named.New i4, self)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::attempts]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.attempts_loop.body
  (kept : Slice Std.Usize) (fresh : Slice Std.Usize)
  (first : Array Std.Usize 2#usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) (order : items.Order) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × items.Order) (coordinator.Coordinator ×
    items.Order))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, order))
  | some i =>
    let i1 ← Array.index_usize first 0#usize
    let (k, self1) ← coordinator.Coordinator.pick self kept i i1
    let i2 ← Array.index_usize first 1#usize
    let (f, self2) ← coordinator.Coordinator.pick self1 fresh i i2
    let v ←
      alloc.vec.Vec.push order.attempts (Array.make 2#usize [ k, f ] : Array
        items.Named 2#usize)
    ok (cont (iter1, self2, { order with attempts := v }))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::attempts]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.attempts_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (order : items.Order) (kept : Slice Std.Usize) (fresh : Slice Std.Usize)
  (first : Array Std.Usize 2#usize) :
  Result (coordinator.Coordinator × items.Order)
  := do
  loop
    (fun (iter1, self1, order1) => coordinator.Coordinator.attempts_loop.body
      kept fresh first iter1 self1 order1)
    (iter, self, order)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::attempts]:
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Coordinator.attempts
  (self : coordinator.Coordinator) (order : items.Order) (count1 : Std.Usize)
  (kept : Slice Std.Usize) (fresh : Slice Std.Usize)
  (first : Array Std.Usize 2#usize) :
  Result (coordinator.Coordinator × items.Order)
  := do
  coordinator.Coordinator.attempts_loop { start := 0#usize, «end» := count1 }
    self order kept fresh first

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::parts]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.impl.parts_loop.body
  (free : Array (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) 2#usize)
  (load : alloc.vec.Vec Std.Usize) (kept : alloc.vec.Vec Std.Usize)
  (fresh : alloc.vec.Vec Std.Usize) (leaders : Bool)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (order : items.Order) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × items.Order) (items.Order ×
    coordinator.Coordinator))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (order, self))
  | some c =>
    let (i, i1) ← if leaders
                  then ok (c, 0#usize)
                  else ok (0#usize, c)
    let i2 := alloc.vec.Vec.len order.kept
    let i3 := alloc.vec.Vec.len order.fresh
    let i4 ← Array.index_usize (Array.make 2#usize [ i2, i3 ]) 0#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        kept c
    let i6 ← i4 + i5
    let v ←
      alloc.vec.Vec.resize items.New.Insts.CoreCloneClone order.kept i6
        { turn := i, slot := i1 }
    let i7 ← Array.index_usize (Array.make 2#usize [ i2, i3 ]) 1#usize
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        fresh c
    let i9 ← i7 + i8
    let v1 ←
      alloc.vec.Vec.resize items.New.Insts.CoreCloneClone order.fresh i9
        { turn := i, slot := i1 }
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        load c
    let v2 ← Array.index_usize free 0#usize
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v2 c
    let s := alloc.vec.Vec.deref v3
    let v4 ← Array.index_usize free 1#usize
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v4 c
    let s1 := alloc.vec.Vec.deref v5
    let (self1, order1) ←
      coordinator.Coordinator.attempts self
        { order with kept := v, fresh := v1 } i10 s s1
        (Array.make 2#usize [ i2, i3 ])
    ok (cont (iter1, self1, order1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::parts]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.impl.parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (free : Array (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) 2#usize)
  (load : alloc.vec.Vec Std.Usize) (kept : alloc.vec.Vec Std.Usize)
  (fresh : alloc.vec.Vec Std.Usize) (leaders : Bool) (order : items.Order) :
  Result (items.Order × coordinator.Coordinator)
  := do
  loop
    (fun (iter1, self1, order1) => coordinator.Coordinator.impl.parts_loop.body
      free load kept fresh leaders iter1 self1 order1)
    (iter, self, order)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::parts]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.impl.parts
  (self : coordinator.Coordinator) (size : Std.Usize) :
  Result (items.Order × coordinator.Coordinator)
  := do
  let v ← coordinator.Coordinator.free self profile.Kind.Kept
  let v1 ← coordinator.Coordinator.free self profile.Kind.Fresh
  let ((v2, v3, v4), self1) ←
    coordinator.Coordinator.shares self size (Array.make 2#usize [ v, v1 ])
      self.ahead
  let s := alloc.vec.Vec.deref v2
  let i ← coordinator.total s
  let s1 := alloc.vec.Vec.deref v3
  let i1 ← coordinator.total s1
  let i2 ← i + i1
  let s2 := alloc.vec.Vec.deref v4
  let i3 ← coordinator.total s2
  let i4 ← i2 + i3
  let (self2, shares) ←
    if i4 = 0#usize
    then
      do
      let (shares1, self3) ←
        coordinator.Coordinator.shares self1 size
          (Array.make 2#usize [ v, v1 ]) false
      ok (self3, shares1)
    else ok (self1, (v2, v3, v4))
  let p ← coordinator.Coordinator.classes self2
  let (load, kept, fresh) := shares
  let (classes, leaders) := p
  let (self3, online) ←
    if self.group.profile.fixed
    then
      if self.group.profile.t < self.group.profile.m
      then ok (self2, self2.online)
      else ok (self2, 0#u32)
    else ok (self2, 0#u32)
  coordinator.Coordinator.impl.parts_loop
    { start := 0#usize, «end» := classes } self3 (Array.make 2#usize [ v, v1 ])
    load kept fresh leaders
    {
      online,
      kept := (alloc.vec.Vec.new items.New),
      fresh := (alloc.vec.Vec.new items.New),
      attempts := (alloc.vec.Vec.new (Array items.Named 2#usize)),
      gates := 0#usize
    }

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::order]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.order
  (self : coordinator.Coordinator) (attempts : Std.Usize)
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (items.Order × seed_engine.name.Request)
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.ready
  let lacking ← lift (core.num.Usize.saturating_sub attempts i)
  let b := core.option.Option.is_some self.work
  if (b || (attempts = 0#usize)) || (lacking > profile.MOST)
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let lacking1 ← if lacking = 0#usize
                   then ok 1#usize
                   else ok lacking
    let size ← coordinator.whole lacking1 self.group.profile.slots
    if size > profile.MOST
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let i1 := alloc.vec.Vec.len self.ready
      let i2 ← party.MOST_HELD / 4#usize
      let i3 ← i2 - size
      if i1 > i3
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let r ← coordinator.take_salts salts
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i4 := alloc.vec.Vec.len val
          if i4 != self.group.profile.m
          then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
          else
            let s ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice (items.Name ×
                Std.U32)) self.stale { start := self.asked }
            let v ←
              alloc.slice.Slice.to_vec (BuiltinClone (items.Name × Std.U32)) s
            let (order, self1) ←
              coordinator.Coordinator.impl.parts
                { self with stale := v, asked := 0#usize } size
            let i5 := alloc.vec.Vec.len self1.ready
            let i6 := alloc.vec.Vec.len order.attempts
            let all ← i5 + i6
            let share ←
              if self.group.profile.flat
              then if self.group.profile.fixed
                   then ok 4#usize
                   else ok 3#usize
              else ok 4#usize
            let i7 ← core.num.Usize.div_ceil all share
            let i8 ← 3#usize * share
            let i9 ← all / i8
            let wanted ← i7 + i9
            let i10 := alloc.vec.Vec.len self1.gates
            let i11 ← lift (core.num.Usize.saturating_sub wanted i10)
            let i12 ← coordinator.lesser i11 profile.MOST
            let v1 ← items.Order.encode { order with gates := i12 }
            ok (core.result.Result.Ok ({ order with gates := i12 },
              {
                kid := self1.group.kid,
                setup := self1.setup,
                preparers := self1.preparers,
                outsiders := 0#u32,
                body := v1,
                salts := val
              }), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (items.Order × seed_engine.name.Request) (core.convert.FromSame
              seed_engine.Abort) residual
          ok (r1, self)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::find]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.find_loop.body
  (v : alloc.vec.Vec coordinator.Known) («name» : items.Name)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) v i
    let b ← items.Name.Insts.CoreCmpPartialEqName.eq k.name «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::find]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.find_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Known)
  («name» : items.Name) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.find_loop.body v «name» iter1
      out1)
    (iter, out)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::find]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.find
  (self : coordinator.Coordinator) («name» : items.Name) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.parts
  coordinator.Coordinator.find_loop { start := 0#usize, «end» := i } 
    self.parts «name» none

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::carried]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.carried_loop.body
  (self : coordinator.Coordinator)
  (names : alloc.vec.Vec (items.Name × profile.Kind))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (items.Origin × items.New)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (items.Origin × items.New))) (alloc.vec.Vec (items.Origin × items.New)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (items.Name ×
        profile.Kind)) names i
    let o1 ← coordinator.Coordinator.find self n
    match o1 with
    | none => ok (cont (iter1, out))
    | some «at» =>
      let k ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Known) self.parts «at»
      let k1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Known) self.parts «at»
      let out1 ← alloc.vec.Vec.push out (k.origin, k1.new)
      ok (cont (iter1, out1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::carried]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.carried_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (names : alloc.vec.Vec (items.Name × profile.Kind))
  (out : alloc.vec.Vec (items.Origin × items.New)) :
  Result (alloc.vec.Vec (items.Origin × items.New))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.carried_loop.body self names
      iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::carried]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.carried
  (self : coordinator.Coordinator) (order : items.Order) :
  Result (alloc.vec.Vec (items.Origin × items.New))
  := do
  let names ← items.Order.carried order
  let i := alloc.vec.Vec.len names
  coordinator.Coordinator.carried_loop { start := 0#usize, «end» := i } self
    names (alloc.vec.Vec.new (items.Origin × items.New))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::drop_ready]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.drop_ready_loop.body
  (batch1 : Option (Array Std.U8 64#usize))
  (ready : alloc.vec.Vec coordinator.Ready)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Ready)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Ready)) (alloc.vec.Vec coordinator.Ready))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Ready) ready i
    let b ← coordinator.within r.name batch1
    if b
    then ok (cont (iter1, v))
    else
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Ready) ready i
      let v1 ← alloc.vec.Vec.push v r1
      ok (cont (iter1, v1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::drop_ready]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.drop_ready_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Ready)
  (batch1 : Option (Array Std.U8 64#usize))
  (ready : alloc.vec.Vec coordinator.Ready) :
  Result (alloc.vec.Vec coordinator.Ready)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.drop_ready_loop.body batch1
      ready iter1 v1)
    (iter, v)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::drop_ready]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.drop_ready
  (self : coordinator.Coordinator) (batch1 : Option (Array Std.U8 64#usize)) :
  Result coordinator.Coordinator
  := do
  let (ready, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault coordinator.Ready)
      self.ready
  let i := alloc.vec.Vec.len ready
  let v1 ←
    coordinator.Coordinator.drop_ready_loop { start := 0#usize, «end» := i } v
      batch1 ready
  ok { self with ready := v1 }

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::drop_gates]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.drop_gates_loop.body
  (batch1 : Option (Array Std.U8 64#usize)) (gates1 : alloc.vec.Vec items.Name)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec items.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Name)) (alloc.vec.Vec items.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Name)
        gates1 i
    let b ← coordinator.within n batch1
    if b
    then ok (cont (iter1, v))
    else
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Name)
          gates1 i
      let v1 ← alloc.vec.Vec.push v n1
      ok (cont (iter1, v1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::drop_gates]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.drop_gates_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec items.Name)
  (batch1 : Option (Array Std.U8 64#usize)) (gates1 : alloc.vec.Vec items.Name)
  :
  Result (alloc.vec.Vec items.Name)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.drop_gates_loop.body batch1
      gates1 iter1 v1)
    (iter, v)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::drop_gates]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.drop_gates
  (self : coordinator.Coordinator) (batch1 : Option (Array Std.U8 64#usize)) :
  Result coordinator.Coordinator
  := do
  let (gates1, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault items.Name)
      self.gates
  let i := alloc.vec.Vec.len gates1
  let v1 ←
    coordinator.Coordinator.drop_gates_loop { start := 0#usize, «end» := i } v
      batch1 gates1
  ok { self with gates := v1 }

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::drop_parts]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.drop_parts_loop.body
  (i : Std.U32) (batch1 : Option (Array Std.U8 64#usize))
  (carried : Slice (items.Name × profile.Kind))
  (parts : alloc.vec.Vec coordinator.Known)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Known)
  (v1 : alloc.vec.Vec (items.Name × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec (items.Name × Std.U32)))
    ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec (items.Name ×
    Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i1 =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) parts i1
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq k.state pool.State.Locked
    if b
    then
      let k1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Known) parts i1
      let v2 ← alloc.vec.Vec.push v1 (k1.name, i)
      ok (cont (iter1, v, v2))
    else
      let k1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Known) parts i1
      let b1 ← coordinator.carries carried k1
      if b1
      then
        let k2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            coordinator.Known) parts i1
        let v2 ← alloc.vec.Vec.push v1 (k2.name, i)
        ok (cont (iter1, v, v2))
      else
        let k2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            coordinator.Known) parts i1
        let b2 ← coordinator.within k2.name batch1
        if b2
        then ok (cont (iter1, v, v1))
        else
          let k3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              coordinator.Known) parts i1
          let v2 ← alloc.vec.Vec.push v k3
          ok (cont (iter1, v2, v1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::drop_parts]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.drop_parts_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec coordinator.Known)
  (v1 : alloc.vec.Vec (items.Name × Std.U32))
  (batch1 : Option (Array Std.U8 64#usize))
  (carried : Slice (items.Name × profile.Kind))
  (parts : alloc.vec.Vec coordinator.Known) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec (items.Name ×
    Std.U32)))
  := do
  loop
    (fun (iter1, v2, v3) => coordinator.Coordinator.drop_parts_loop.body i
      batch1 carried parts iter1 v2 v3)
    (iter, v, v1)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::drop_parts]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.drop_parts
  (self : coordinator.Coordinator) (batch1 : Option (Array Std.U8 64#usize))
  (carried : Slice (items.Name × profile.Kind)) :
  Result coordinator.Coordinator
  := do
  let (parts, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault coordinator.Known)
      self.parts
  let i := alloc.vec.Vec.len parts
  let (v1, v2) ←
    coordinator.Coordinator.drop_parts_loop { start := 0#usize, «end» := i }
      self.preparers v self.stale batch1 carried parts
  ok { self with parts := v1, stale := v2 }

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::give_up]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.give_up_loop.body
  (batch1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some index =>
    let v ←
      alloc.vec.Vec.push self.stale (({ batch := batch1, index } : items.Name),
        self.preparers)
    ok (cont (iter1, { self with stale := v }))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::give_up]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.give_up_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (batch1 : Array Std.U8 64#usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.give_up_loop.body batch1
      iter1 self1)
    (iter, self)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::give_up]:
    Source: 'yedoma/src/coordinator.rs' -/
@[reducible]
def _root_.yedoma.coordinator.Coordinator.give_up
  (self : coordinator.Coordinator) (batch1 : Array Std.U8 64#usize)
  (count1 : Std.Usize) :
  Result coordinator.Coordinator
  := do
  coordinator.Coordinator.give_up_loop { start := 0#usize, «end» := count1 }
    self batch1

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::fail]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.fail
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (o, o1) := core.option.Option.take self.ended
  let (self1, batch1, carried) ←
    match o with
    | none =>
      ok ({ self with ended := o1, work := none }, none, alloc.vec.Vec.new
        (items.Name × profile.Kind))
    | some p =>
      do
      let (digest, order) := p
      let carried1 ← items.Order.carried order
      let i ← items.Order.gate order order.gates
      let self2 ←
        coordinator.Coordinator.give_up { self with ended := o1, work := none }
          digest i
      ok (self2, some digest, carried1)
  let s := alloc.vec.Vec.deref carried
  let self2 ← coordinator.Coordinator.drop_parts self1 batch1 s
  let self3 ← coordinator.Coordinator.drop_gates self2 batch1
  coordinator.Coordinator.drop_ready self3 batch1

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::request]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.request
  (self : coordinator.Coordinator) (attempts : Std.Usize)
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (r, self1) ← coordinator.Coordinator.order self attempts salts
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (order, request) := val
    let v ← coordinator.Coordinator.carried self1 order
    let s := alloc.vec.Vec.deref v
    let r1 ← batch.Watch.new self1.group self1.terms request order s
    match r1 with
    | core.result.Result.Ok watch =>
      let v1 ← seed_engine.name.Request.encode request
      ok (core.result.Result.Ok v1,
        { self1 with work := (some { watch := (some watch), order }) })
    | core.result.Result.Err why =>
      let self2 ← coordinator.Coordinator.fail self1
      ok (core.result.Result.Err why, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self1)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::free_locked]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.free_locked_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Known)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Known)) (alloc.vec.Vec coordinator.Known))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) v i
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq k.state pool.State.Locked
    if b
    then
      let (k1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Known) v i
      let v1 := index_mut_back { k1 with state := pool.State.Free }
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::free_locked]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.free_locked_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Known)
  :
  Result (alloc.vec.Vec coordinator.Known)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.free_locked_loop.body iter1 v1)
    (iter, v)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::free_locked]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.free_locked
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let i := alloc.vec.Vec.len self.parts
  let v ←
    coordinator.Coordinator.free_locked_loop { start := 0#usize, «end» := i }
      self.parts
  ok { self with parts := v }

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::take_part]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.take_part
  (self : coordinator.Coordinator) («name» : items.Name) :
  Result ((Option coordinator.Known) × coordinator.Coordinator)
  := do
  let o ← coordinator.Coordinator.find self «name»
  match o with
  | none => ok (none, self)
  | some «at» =>
    let (k, v) ← alloc.vec.Vec.swap_remove Global self.parts «at»
    ok (some k, { self with parts := v })

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::bind]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.bind
  (self : coordinator.Coordinator) (order : items.Order) (seen : items.Seen)
  (k : Std.Usize) :
  Result ((Option coordinator.Ready) × coordinator.Coordinator)
  := do
  let i ← items.Order.index order profile.Kind.Low k
  let first ← items.Order.name order seen.digest k 0#usize
  let n ← items.Order.name order seen.digest k 1#usize
  let (fresh, self1) ← coordinator.Coordinator.take_part self n
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
      seen.attempts k
  let o ← coordinator.Coordinator.find self1 first
  if b
  then
    match fresh with
    | none => ok (none, self1)
    | some fresh1 =>
      match o with
      | none => ok (none, self1)
      | some «at» =>
        let kept ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            coordinator.Known) self1.parts «at»
        let i1 := alloc.vec.Vec.len order.attempts
        let i2 ← profile.Profile.bit_slot self1.group.profile k i1
        let (k1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            coordinator.Known) self1.parts «at»
        let v :=
          index_mut_back
            {
              k1
                with
                state :=
                  (pool.State.Bound { batch := seen.digest, index := i })
            }
        ok (some
          {
            «name» := { batch := seen.digest, index := i },
            kept := first,
            facts :=
              {
                rid := seen.rid,
                index :=
                  (Array.make 3#usize [
                    i, kept.name.index, fresh1.name.index
                    ]),
                bits := (Array.make 3#usize [ i2, kept.bits, fresh1.bits ]),
                long := (Array.make 2#usize [ kept.new.slot, fresh1.new.slot ])
              }
          }, { self1 with parts := v })
  else ok (none, self1)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::bind_all]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.bind_all_loop.body
  (i : Std.U32) (v : alloc.vec.Vec items.New) (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (seen : items.Seen) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) (out : alloc.vec.Vec coordinator.Ready) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec coordinator.Ready))
    ((alloc.vec.Vec coordinator.Ready) × coordinator.Coordinator))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some k =>
    let (o1, self1) ←
      coordinator.Coordinator.bind self
        { online := i, kept := v, fresh := v1, attempts := v2, gates := i1 }
        seen k
    match o1 with
    | none =>
      let i2 ← self1.counts.void + 1#u64
      ok (cont (iter1,
        { self1 with counts := { self1.counts with void := i2 } }, out))
    | some ready =>
      let out1 ← alloc.vec.Vec.push out ready
      ok (cont (iter1, self1, out1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::bind_all]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.bind_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (i : Std.U32) (v : alloc.vec.Vec items.New) (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (seen : items.Seen) (out : alloc.vec.Vec coordinator.Ready) :
  Result ((alloc.vec.Vec coordinator.Ready) × coordinator.Coordinator)
  := do
  loop
    (fun (iter1, self1, out1) => coordinator.Coordinator.bind_all_loop.body i v
      v1 v2 i1 seen iter1 self1 out1)
    (iter, self, out)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::bind_all]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.bind_all
  (self : coordinator.Coordinator) (order : items.Order) (seen : items.Seen) :
  Result ((alloc.vec.Vec coordinator.Ready) × coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len order.attempts
  let out := alloc.vec.Vec.with_capacity coordinator.Ready i
  let i1 := alloc.vec.Vec.len order.attempts
  coordinator.Coordinator.bind_all_loop { start := 0#usize, «end» := i1 } self
    order.online order.kept order.fresh order.attempts order.gates seen out

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::note_parts]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.note_parts_loop.body
  (order : items.Order) (seen : items.Seen) (kind : profile.Kind)
  (list : Slice items.New) (made : Slice Bool)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 := Slice.len list
    let bits ← profile.Profile.bit_slot self.group.profile i i1
    let index ← items.Order.index order kind i
    let b ← Slice.index_usize made i
    if b
    then
      let n ← Slice.index_usize list i
      let v ←
        alloc.vec.Vec.push self.parts
          ({
             «name» := { batch := seen.digest, index },
             origin :=
               {
                 rid := seen.rid,
                 index,
                 preparers := self.preparers,
                 online := order.online
               },
             kind,
             new := n,
             bits,
             state := pool.State.Locked
           } : coordinator.Known)
      ok (cont (iter1, { self with parts := v }))
    else ok (cont (iter1, self))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::note_parts]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.note_parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (order : items.Order) (seen : items.Seen) (kind : profile.Kind)
  (list : Slice items.New) (made : Slice Bool) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.note_parts_loop.body order
      seen kind list made iter1 self1)
    (iter, self)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::note_parts]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.note_parts
  (self : coordinator.Coordinator) (order : items.Order) (seen : items.Seen)
  (kind : profile.Kind) (list : Slice items.New) (made : Slice Bool) :
  Result coordinator.Coordinator
  := do
  let i := Slice.len list
  coordinator.Coordinator.note_parts_loop { start := 0#usize, «end» := i } self
    order seen kind list made

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::pass]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.pass_loop.body
  (a : Array Std.U8 64#usize) (i : Std.U32) (v : alloc.vec.Vec items.New)
  (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (gates1 : alloc.vec.Vec items.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Name)) (alloc.vec.Vec items.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gates1)
  | some i2 =>
    let i3 ←
      items.Order.gate
        { online := i, kept := v, fresh := v1, attempts := v2, gates := i1 } i2
    let gates2 ←
      alloc.vec.Vec.push gates1 ({ batch := a, index := i3 } : items.Name)
    ok (cont (iter1, gates2))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::pass]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.pass_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U32) (v : alloc.vec.Vec items.New) (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (gates1 : alloc.vec.Vec items.Name) :
  Result (alloc.vec.Vec items.Name)
  := do
  loop
    (fun (iter1, gates2) => coordinator.Coordinator.pass_loop.body a i v v1 v2
      i1 iter1 gates2)
    (iter, gates1)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::pass]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.pass
  (self : coordinator.Coordinator) (seen : items.Seen) :
  Result coordinator.Coordinator
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none => ok { self with work := o1 }
  | some w =>
    let s := alloc.vec.Vec.deref w.order.kept
    let s1 := alloc.vec.Vec.deref seen.kept
    let self1 ←
      coordinator.Coordinator.note_parts { self with work := o1 } w.order seen
        profile.Kind.Kept s s1
    let s2 := alloc.vec.Vec.deref w.order.fresh
    let s3 := alloc.vec.Vec.deref seen.fresh
    let self2 ←
      coordinator.Coordinator.note_parts self1 w.order seen profile.Kind.Fresh
        s2 s3
    let (ready, self3) ← coordinator.Coordinator.bind_all self2 w.order seen
    let gates1 := alloc.vec.Vec.with_capacity items.Name w.order.gates
    let s4 := alloc.vec.Vec.deref ready
    let s5 := alloc.vec.Vec.deref self3.ready
    let v ← coordinator.ahead_of coordinator.Ready.Insts.CoreMarkerCopy s4 s5
    let self4 ← coordinator.Coordinator.free_locked { self3 with ready := v }
    let gates2 ←
      coordinator.Coordinator.pass_loop
        { start := 0#usize, «end» := w.order.gates } seen.digest w.order.online
        w.order.kept w.order.fresh w.order.attempts w.order.gates gates1
    let s6 := alloc.vec.Vec.deref gates2
    let s7 := alloc.vec.Vec.deref self4.gates
    let v1 ← coordinator.ahead_of items.Name.Insts.CoreMarkerCopy s6 s7
    ok { self4 with gates := v1, ended := (some (seen.digest, w.order)) }

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::runs_on]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.runs_on
  (self : coordinator.Coordinator) (batch1 : Option (Array Std.U8 64#usize)) :
  Result Bool
  := do
  match self.live with
  | none => ok false
  | some live =>
    let s := alloc.vec.Vec.deref live.request.attempts
    let b ← coordinator.any_within s batch1
    let s1 := alloc.vec.Vec.deref live.request.gates
    let b1 ← coordinator.any_within s1 batch1
    ok (b || b1)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::knows]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.knows_loop0.body
  (v : alloc.vec.Vec coordinator.Known)
  (batch1 : Option (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) v i
    let b ← coordinator.within k.name batch1
    ok (cont (iter1, out || b))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::knows]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.knows_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Known)
  (batch1 : Option (Array Std.U8 64#usize)) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.knows_loop0.body v batch1
      iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::knows]: loop body 1:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.knows_loop1.body
  (v : alloc.vec.Vec coordinator.Ready)
  (batch1 : Option (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Ready) v i
    let b ← coordinator.within r.name batch1
    ok (cont (iter1, out || b))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::knows]: loop 1:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.knows_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Ready)
  (batch1 : Option (Array Std.U8 64#usize)) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.knows_loop1.body v batch1
      iter1 out1)
    (iter, out)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::knows]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.knows
  (self : coordinator.Coordinator) (batch1 : Option (Array Std.U8 64#usize)) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.gates
  let b ← coordinator.any_within s batch1
  let b1 ← coordinator.Coordinator.runs_on self batch1
  let i := alloc.vec.Vec.len self.parts
  let out ←
    coordinator.Coordinator.knows_loop0 { start := 0#usize, «end» := i }
      self.parts batch1 (b || b1)
  let i1 := alloc.vec.Vec.len self.ready
  coordinator.Coordinator.knows_loop1 { start := 0#usize, «end» := i1 }
    self.ready batch1 out

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::end]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.end
  (self : coordinator.Coordinator) (seen : items.Seen)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  let b ← coordinator.Coordinator.knows self (some seen.digest)
  if b
  then
    let self1 ← coordinator.Coordinator.fail self
    ok (core.result.Result.Err seed_engine.Abort.Used, self1)
  else
    let self1 ← coordinator.Coordinator.pass self seen
    ok (core.result.Result.Ok (replies, true), self1)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::batch]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.batch
  (self : coordinator.Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some w =>
    match w.watch with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
    | some watch =>
      let (r, watch1) ← batch.Watch.round watch messages
      match r with
      | core.result.Result.Ok replies =>
        let o ← batch.Watch.seen watch1
        match o with
        | none =>
          ok (core.result.Result.Ok (replies, false),
            { self with work := (some { w with watch := (some watch1) }) })
        | some seen =>
          coordinator.Coordinator.end
            { self with work := (some { w with watch := (some watch1) }) } seen
            replies
      | core.result.Result.Err why =>
        let self1 ←
          coordinator.Coordinator.fail
            { self with work := (some { w with watch := (some watch1) }) }
        ok (core.result.Result.Err why, self1)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::discard]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.discard
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let v ← alloc.vec.Vec.clear Global self.parts
  let v1 ← alloc.vec.Vec.clear Global self.gates
  let v2 ← alloc.vec.Vec.clear Global self.ready
  let v3 ← alloc.vec.Vec.clear Global self.stale
  ok
    {
      self
        with
        parts := v,
        gates := v1,
        ready := v2,
        stale := v3,
        asked := 0#usize,
        ended := none,
        work := none,
        message := none,
        live := none,
        approved := none
    }

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::release_part]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.release_part
  (self : coordinator.Coordinator) («name» : items.Name) (fault : Bool)
  (gone : alloc.vec.Vec items.Name) :
  Result (coordinator.Coordinator × (alloc.vec.Vec items.Name))
  := do
  let o ← coordinator.Coordinator.find self «name»
  match o with
  | none => ok (self, gone)
  | some «at» =>
    if fault
    then
      let (k, v) ← alloc.vec.Vec.swap_remove Global self.parts «at»
      let gone1 ← alloc.vec.Vec.push gone k.name
      ok ({ self with parts := v }, gone1)
    else
      let k ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Known) self.parts «at»
      let b ←
        pool.State.Insts.CoreCmpPartialEqState.eq k.state pool.State.Spent
      if b
      then
        let (k1, v) ← alloc.vec.Vec.swap_remove Global self.parts «at»
        let gone1 ← alloc.vec.Vec.push gone k1.name
        ok ({ self with parts := v }, gone1)
      else
        let (k1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            coordinator.Known) self.parts «at»
        let v := index_mut_back { k1 with state := pool.State.Free }
        ok ({ self with parts := v }, gone)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::release_parts]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.release_parts_loop.body
  (kept : Slice items.Name) (fault : Bool)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (gone : alloc.vec.Vec items.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec items.Name))
    (coordinator.Coordinator × (alloc.vec.Vec items.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, gone))
  | some a =>
    let n ← Slice.index_usize kept a
    let (self1, gone1) ← coordinator.Coordinator.release_part self n fault gone
    ok (cont (iter1, self1, gone1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::release_parts]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.release_parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (kept : Slice items.Name) (fault : Bool) (gone : alloc.vec.Vec items.Name) :
  Result (coordinator.Coordinator × (alloc.vec.Vec items.Name))
  := do
  loop
    (fun (iter1, self1, gone1) =>
      coordinator.Coordinator.release_parts_loop.body kept fault iter1 self1
      gone1)
    (iter, self, gone)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::release_parts]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.release_parts
  (self : coordinator.Coordinator) (kept : Slice items.Name) (fault : Bool)
  (gone : alloc.vec.Vec items.Name) :
  Result (coordinator.Coordinator × (alloc.vec.Vec items.Name))
  := do
  let i := Slice.len kept
  coordinator.Coordinator.release_parts_loop { start := 0#usize, «end» := i }
    self kept fault gone

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::release_gates]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.release_gates_loop.body
  (gates1 : Slice items.Name) (spent : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (fault : Bool) (gone : alloc.vec.Vec items.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × Bool × (alloc.vec.Vec items.Name))
    (coordinator.Coordinator × (alloc.vec.Vec items.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, gone))
  | some g =>
    if fault
    then
      let n ← Slice.index_usize gates1 g
      let gone1 ← alloc.vec.Vec.push gone n
      ok (cont (iter1, self, true, gone1))
    else
      let i ← spent >>> g
      let i1 ← lift (i &&& 1#u32)
      if i1 = 1#u32
      then
        let n ← Slice.index_usize gates1 g
        let gone1 ← alloc.vec.Vec.push gone n
        ok (cont (iter1, self, false, gone1))
      else
        let n ← Slice.index_usize gates1 g
        let v ← alloc.vec.Vec.push self.gates n
        ok (cont (iter1, { self with gates := v }, false, gone))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::release_gates]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.release_gates_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (gates1 : Slice items.Name) (spent : Std.U32) (fault : Bool)
  (gone : alloc.vec.Vec items.Name) :
  Result (coordinator.Coordinator × (alloc.vec.Vec items.Name))
  := do
  loop
    (fun (iter1, self1, fault1, gone1) =>
      coordinator.Coordinator.release_gates_loop.body gates1 spent iter1 self1
      fault1 gone1)
    (iter, self, fault, gone)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::release_gates]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.release_gates
  (self : coordinator.Coordinator) (gates1 : Slice items.Name)
  (spent : Std.U32) (fault : Bool) (gone : alloc.vec.Vec items.Name) :
  Result (coordinator.Coordinator × (alloc.vec.Vec items.Name))
  := do
  let i := Slice.len gates1
  coordinator.Coordinator.release_gates_loop { start := 0#usize, «end» := i }
    self gates1 spent fault gone

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::list]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.list_loop.body
  (gone : Slice items.Name) («to» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    if «to» != 0#u32
    then
      let n ← Slice.index_usize gone i
      let v ← alloc.vec.Vec.push self.stale (n, «to»)
      ok (cont (iter1, { self with stale := v }))
    else ok (cont (iter1, self))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::list]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.list_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (gone : Slice items.Name) («to» : Std.U32) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.list_loop.body gone «to»
      iter1 self1)
    (iter, self)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::list]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.list
  (self : coordinator.Coordinator) (gone : Slice items.Name) («to» : Std.U32) :
  Result coordinator.Coordinator
  := do
  let i := Slice.len gone
  coordinator.Coordinator.list_loop { start := 0#usize, «end» := i } self gone
    «to»

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::close]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.close
  (self : coordinator.Coordinator) (fault : Bool) :
  Result coordinator.Coordinator
  := do
  let (o, o1) := core.option.Option.take self.live
  match o with
  | none => ok { self with live := o1 }
  | some live =>
    let (live1, «to») ←
      if fault
      then ok (live, self.preparers)
      else
        do
        let i ← lift (~~~ live.request.online)
        let to1 ← lift (self.preparers &&& i)
        ok (live, to1)
    let gone ←
      alloc.vec.CloneVec.clone items.Name.Insts.CoreCloneClone
        live1.request.attempts
    let s := alloc.vec.Vec.deref live1.kept
    let (self1, gone1) ←
      coordinator.Coordinator.release_parts { self with live := o1 } s fault
        gone
    let s1 := alloc.vec.Vec.deref live1.request.gates
    let (self2, gone2) ←
      coordinator.Coordinator.release_gates self1 s1 live1.spent fault gone1
    let s2 := alloc.vec.Vec.deref gone2
    let self3 ← coordinator.Coordinator.list self2 s2 «to»
    if fault
    then ok { self3 with approved := none }
    else ok self3

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::abandon]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.abandon
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  coordinator.Coordinator.close self true

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::next]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.next_loop.body
  (v : alloc.vec.Vec coordinator.Ready) (all : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (names : alloc.vec.Vec items.Name)
  (facts : alloc.vec.Vec sign.Facts) (kept : alloc.vec.Vec items.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Name) × (alloc.vec.Vec sign.Facts) × (alloc.vec.Vec items.Name))
    ((alloc.vec.Vec items.Name) × (alloc.vec.Vec sign.Facts) × (alloc.vec.Vec
    items.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (names, facts, kept))
  | some i =>
    let i1 ← all - 1#usize
    let i2 ← i1 - i
    let next ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Ready) v i2
    let names1 ← alloc.vec.Vec.push names next.name
    let facts1 ← alloc.vec.Vec.push facts next.facts
    let kept1 ← alloc.vec.Vec.push kept next.kept
    ok (cont (iter1, names1, facts1, kept1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::next]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.next_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Ready)
  (names : alloc.vec.Vec items.Name) (facts : alloc.vec.Vec sign.Facts)
  (kept : alloc.vec.Vec items.Name) (all : Std.Usize) :
  Result ((alloc.vec.Vec items.Name) × (alloc.vec.Vec sign.Facts) ×
    (alloc.vec.Vec items.Name))
  := do
  loop
    (fun (iter1, names1, facts1, kept1) =>
      coordinator.Coordinator.next_loop.body v all iter1 names1 facts1 kept1)
    (iter, names, facts, kept)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::next]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.next
  (self : coordinator.Coordinator) (count1 : Std.Usize) :
  Result (((alloc.vec.Vec items.Name) × (alloc.vec.Vec sign.Facts) ×
    (alloc.vec.Vec items.Name)) × coordinator.Coordinator)
  := do
  let all := alloc.vec.Vec.len self.ready
  let (names, facts, kept) ←
    coordinator.Coordinator.next_loop { start := 0#usize, «end» := count1 }
      self.ready (alloc.vec.Vec.new items.Name) (alloc.vec.Vec.new sign.Facts)
      (alloc.vec.Vec.new items.Name) all
  let i ← all - count1
  let v ← alloc.vec.Vec.truncate Global self.ready i
  ok ((names, facts, kept), { self with ready := v })

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::start]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.start
  (self : coordinator.Coordinator) (closes : Bool) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  match self.message with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some p =>
    match self.live with
    | none =>
      let (mu, message) := p
      let wanted ←
        if self.at_once = 0#usize
        then ok 1#usize
        else coordinator.lesser self.at_once profile.MOST_AT_ONCE
      let i := alloc.vec.Vec.len self.ready
      let count1 ← coordinator.lesser wanted i
      let i1 := alloc.vec.Vec.len self.gates
      let i2 ← coordinator.lesser i1 count1
      let gates1 ← coordinator.lesser i2 2#usize
      if gates1 = 0#usize
      then
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ party.CLOSE ] : Array
            Std.U8 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let i3 ← lift (UScalar.cast_fromBool .Usize closes)
        let i4 ← i3 * self.group.profile.t
        let v ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            ret i4
        ok (core.result.Result.Ok (coordinator.Turn.Empty v),
          { self with ended := none })
      else
        let i3 := alloc.vec.Vec.len self.gates
        let left ← i3 - gates1
        let ((attempts, facts, kept), self1) ←
          coordinator.Coordinator.next { self with ended := none } count1
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            items.Name) self1.gates { start := left }
        let named ← alloc.slice.Slice.to_vec items.Name.Insts.CoreCloneClone s
        let v ← alloc.vec.Vec.truncate Global self1.gates left
        let s1 := alloc.vec.Vec.deref facts
        let r ←
          sign.Script.new self1.group self1.terms
            {
              online := self.online,
              approvers := self.approvers,
              mu,
              message,
              approved := self.approved,
              attempts,
              gates := named
            } s1 self1.limits
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (script, plan) := val
          let «name» ←
            sign.Request.name
              {
                online := self.online,
                approvers := self.approvers,
                mu,
                message,
                approved := self.approved,
                attempts,
                gates := named
              } self1.group.kid self1.setup
          let out ←
            sign.Request.start
              {
                online := self.online,
                approvers := self.approvers,
                mu,
                message,
                approved := self.approved,
                attempts,
                gates := named
              }
          let relay ← seed_engine.relay.Relay.open plan «name»
          let b := core.option.Option.is_none self.approved
          let i4 ← self1.counts.runs + 1#u64
          let i5 ← lift (UScalar.cast .U64 count1)
          let i6 ← self1.counts.started + i5
          let i7 ← core.num.U32.count_ones self.online
          let i8 ← lift (UScalar.cast .Usize i7)
          let v1 ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) out i8
          ok (core.result.Result.Ok (coordinator.Turn.Send v1),
            {
              self1
                with
                gates := v,
                live :=
                  (some
                    {
                      request :=
                        {
                          online := self.online,
                          approvers := self.approvers,
                          mu,
                          message,
                          approved := self.approved,
                          attempts,
                          gates := named
                        },
                      «name»,
                      kept,
                      script,
                      relay,
                      asks := (self1.group.profile.approval && b),
                      spent := 0#u32
                    }),
                counts := { self1.counts with runs := i4, started := i6 }
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              coordinator.Turn (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r1, { self1 with gates := v })
    | some _ => ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::begin]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.begin
  (self : coordinator.Coordinator) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let o ← party.digests self.group ctx message
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  | some _ =>
    let closes := core.option.Option.is_some self.live
    let self1 ← coordinator.Coordinator.close self true
    coordinator.Coordinator.start { self1 with message := o, approved := none }
      closes

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::resume]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.resume
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  coordinator.Coordinator.start self false

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::sums]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.sums_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let v ← Slice.index_usize answers j
    let s1 := alloc.vec.Vec.deref v
    let s2 ← coordinator.add_macs s j s1
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::sums]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.sums_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.sums_loop.body answers iter1
      out1)
    (iter, out)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::sums]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.sums
  (request : sign.Request) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let all ← seed_engine.program.members request.online
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 32#usize
  let i := alloc.vec.Vec.len all
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v i
  let i1 := Slice.len answers
  let i2 := alloc.vec.Vec.len all
  if i1 != i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let s := alloc.vec.Vec.deref all
    let b ← coordinator.sized s request.approvers answers
    if b
    then
      let i3 := alloc.vec.Vec.len all
      let out1 ←
        coordinator.Coordinator.sums_loop { start := 0#usize, «end» := i3 }
          answers out
      ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::signature]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.signature
  (self : coordinator.Coordinator) (live : coordinator.Live) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
      live.script.tries live.script.current
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 5#usize a
  let v ←
    sign.Script.opened seed_engine.relay.Relay.Insts.YedomaSignShown
      live.script live.relay
  let s := alloc.vec.Vec.deref v
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut z)
  let s2 ← give.unflatten s s1
  let i ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let s3 ← lift (Array.to_slice t.c_tilde)
  let z1 := to_slice_mut_back s2
  let s4 ← lift (Array.to_slice z1)
  let s5 ← lift (Array.to_slice t.w1)
  let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
  let (made, s7) ← mldsa.verify.PublicKey.assemble_for self.key t.c s3 s4 s5 s6
  if made
  then
    let sig1 := deref_mut_back s7
    let s8 := alloc.vec.Vec.deref sig1
    let good ← mldsa.verify.PublicKey.verify_mu self.key live.request.mu s8
    ok (sig1, good)
  else let sig1 := deref_mut_back s7
       ok (sig1, false)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::finish]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.finish
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  match self.live with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some live =>
    let (sig, good) ← coordinator.Coordinator.signature self live
    let i ← self.counts.released + 1#u64
    let self1 ←
      coordinator.Coordinator.close
        { self with counts := { self.counts with released := i } } (¬ good)
    if good
    then
      ok (core.result.Result.Ok (coordinator.Turn.Signed sig),
        { self1 with message := none, approved := none })
    else
      ok (core.result.Result.Err seed_engine.Abort.Test,
        { self1 with approved := none })

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::spend_part]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.spend_part_loop.body
  («name» : items.Name) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Known) (c : coordinator.Counts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Known) × coordinator.Counts) ((alloc.vec.Vec coordinator.Known)
    × coordinator.Counts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, c))
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) v i
    let b ← items.Name.Insts.CoreCmpPartialEqName.eq k.name «name»
    if b
    then
      let (k1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Known) v i
      let i1 ← c.kept + 1#u64
      let v1 := index_mut_back { k1 with state := pool.State.Spent }
      ok (cont (iter1, v1, { c with kept := i1 }))
    else ok (cont (iter1, v, c))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::spend_part]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.spend_part_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Known)
  (c : coordinator.Counts) («name» : items.Name) :
  Result ((alloc.vec.Vec coordinator.Known) × coordinator.Counts)
  := do
  loop
    (fun (iter1, v1, c1) => coordinator.Coordinator.spend_part_loop.body «name»
      iter1 v1 c1)
    (iter, v, c)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::spend_part]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.spend_part
  (self : coordinator.Coordinator) («name» : items.Name) :
  Result coordinator.Coordinator
  := do
  let i := alloc.vec.Vec.len self.parts
  let (v, c) ←
    coordinator.Coordinator.spend_part_loop { start := 0#usize, «end» := i }
      self.parts self.counts «name»
  ok { self with parts := v, counts := c }

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::spend]: loop body 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.yedoma.coordinator.Coordinator.spend_loop.body
  (v : alloc.vec.Vec items.Name) (v1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        k
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Name) v
        i
    let self1 ← coordinator.Coordinator.spend_part self n
    ok (cont (iter1, self1))

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::spend]: loop 0:
    Source: 'yedoma/src/coordinator.rs' -/
@[rust_loop]
def _root_.yedoma.coordinator.Coordinator.spend_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (v : alloc.vec.Vec items.Name) (v1 : alloc.vec.Vec Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.spend_loop.body v v1 iter1
      self1)
    (iter, self)

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::spend]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.spend
  (self : coordinator.Coordinator) (live : coordinator.Live) :
  Result (coordinator.Coordinator × coordinator.Live)
  := do
  let (self1, b, i) ←
    if live.script.spend_gate
    then
      do
      let i1 ← sign.Script.gate live.script
      let i2 ← live.spent >>> i1
      let i3 ← lift (i2 &&& 1#u32)
      let (c, i4) ←
        if i3 = 0#u32
        then
          do
          let i5 ← sign.Script.gate live.script
          let i6 ← 1#u32 <<< i5
          let i7 ← lift (live.spent ||| i6)
          let i8 ← self.counts.gates + 1#u64
          ok ({ self with counts := { self.counts with gates := i8 } }, i7)
        else ok (self, live.spent)
      ok (c, true, i4)
    else ok (self, false, live.spent)
  let b1 ←
    sign.Stage.Insts.CoreCmpPartialEqStage.eq live.script.stage sign.Stage.Band
  let i1 ← lift (UScalar.cast_fromBool .U64 b1)
  let i2 ← self1.counts.bands + i1
  let i3 := alloc.vec.Vec.len live.script.spend
  let self2 ←
    coordinator.Coordinator.spend_loop { start := 0#usize, «end» := i3 }
      { self1 with counts := { self1.counts with bands := i2 } } live.kept
      live.script.spend
  ok (self2,
    { live with script := { live.script with spend_gate := b }, spent := i })

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::relay]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.relay
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    sign.Flow) seed_engine.Abort) × coordinator.Coordinator × coordinator.Live)
  := do
  if live.asks
  then
    let r ← coordinator.Coordinator.sums live.request answers
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (val, sign.Flow.Send none),
        { self with approved := (some live.name) },
        { live with asks := false })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × sign.Flow)
          (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self, live)
  else
    let (r, r1) ← seed_engine.relay.Relay.round live.relay answers
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r2, s) ←
        sign.Script.next seed_engine.relay.Relay.Insts.YedomaSignShown
          live.script self.group r1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | sign.Flow.Send o =>
          match o with
          | none =>
            let (self1, live1) ←
              coordinator.Coordinator.spend self
                { live with script := s, relay := r1 }
            ok (core.result.Result.Ok (val, val1), self1, live1)
          | some plan =>
            let (r3, r4) ← seed_engine.relay.Relay.grow r1 plan
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let (self1, live1) ←
                coordinator.Coordinator.spend self
                  { live with script := s, relay := r4 }
              ok (core.result.Result.Ok (val, sign.Flow.Send none), self1,
                live1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × sign.Flow)
                  (core.convert.FromSame seed_engine.Abort) residual
              ok (r5, self, { live with script := s, relay := r4 })
        | sign.Flow.Close =>
          ok (core.result.Result.Ok (val, sign.Flow.Close), self,
            { live with script := s, relay := r1 })
        | sign.Flow.Released =>
          ok (core.result.Result.Ok (val, sign.Flow.Released), self,
            { live with script := s, relay := r1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × sign.Flow)
            (core.convert.FromSame seed_engine.Abort) residual
        ok (r3, self, { live with script := s, relay := r1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × sign.Flow)
          (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self, { live with relay := r1 })

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::take]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.take
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.live
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with live := o1 })
  | some live =>
    let (out, self1, live1) ←
      coordinator.Coordinator.relay { self with live := o1 } live answers
    let cf ← core.result.Result.Insts.CoreOpsTry.branch out
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (replies, f) := val
      match f with
      | sign.Flow.Send _ =>
        let s := alloc.vec.Vec.deref replies
        let v ← coordinator.marked s
        ok (core.result.Result.Ok (coordinator.Turn.Send v),
          { self1 with live := (some live1) })
      | sign.Flow.Close =>
        let self2 ←
          coordinator.Coordinator.close { self1 with live := (some live1) }
            false
        coordinator.Coordinator.start self2 true
      | sign.Flow.Released =>
        coordinator.Coordinator.finish { self1 with live := (some live1) }
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Turn (core.convert.FromSame seed_engine.Abort) residual
      ok (r, { self1 with live := (some live1) })

/-- [yedoma::coordinator::{yedoma::coordinator::Coordinator}::round]:
    Source: 'yedoma/src/coordinator.rs' -/
def _root_.yedoma.coordinator.Coordinator.round
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (turn, self1) ← coordinator.Coordinator.take self answers
  let b ← core.result.Result.is_err turn
  if b
  then let self2 ← coordinator.Coordinator.close self1 true
       ok (turn, self2)
  else ok (turn, self1)

end yedoma
