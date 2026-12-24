-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.AllocSrcVecMod
import Rust.NunatakCores.Funs.Batch
import Rust.NunatakCores.Funs.CoreSrcArrayEquality
import Rust.NunatakCores.Funs.CoreSrcOption
import Rust.NunatakCores.Funs.Items
import Rust.NunatakCores.Funs.Key
import Rust.NunatakCores.Funs.Party
import Rust.NunatakCores.Funs.Pool
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.View
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.SwapRemove
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::coordinator::MOST_CLOSED]
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.coordinator.MOST_CLOSED : Result Std.Usize := party.MOST_ENTRIES - 4#usize

/-- [nunatak_cores::coordinator::{impl core::clone::Clone for nunatak_cores::coordinator::Counts}::clone]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Counts.Insts.CoreCloneClone.clone
  (self : coordinator.Counts) : Result coordinator.Counts := do
  ok self

/-- Trait implementation: [nunatak_cores::coordinator::{impl core::clone::Clone for nunatak_cores::coordinator::Counts}]
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.Counts.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Counts := {
  clone := coordinator.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::coordinator::{impl core::marker::Copy for nunatak_cores::coordinator::Counts}]
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.Counts.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Counts := {
  cloneInst := coordinator.Counts.Insts.CoreCloneClone
}

/-- [nunatak_cores::coordinator::{impl core::default::Default for nunatak_cores::coordinator::Counts}::default]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Counts.Insts.CoreDefaultDefault.default
  : Result coordinator.Counts := do
  ok
    {
      started := (core.default.DefaultU64.default),
      tried := (core.default.DefaultU64.default),
      blocks := (core.default.DefaultU64.default),
      nonces := (core.default.DefaultU64.default),
      released := (core.default.DefaultU64.default),
      void := (core.default.DefaultU64.default)
    }

/-- Trait implementation: [nunatak_cores::coordinator::{impl core::default::Default for nunatak_cores::coordinator::Counts}]
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.Counts.Insts.CoreDefaultDefault : core.default.Default
  coordinator.Counts := {
  default := coordinator.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_cores::coordinator::{impl core::marker::StructuralPartialEq for nunatak_cores::coordinator::Counts}]
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Counts := {
}

/-- [nunatak_cores::coordinator::{impl core::cmp::PartialEq<nunatak_cores::coordinator::Counts> for nunatak_cores::coordinator::Counts}::eq]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : coordinator.Counts) (other : coordinator.Counts) : Result Bool := do
  if self.started = other.started
  then
    if self.tried = other.tried
    then
      if self.blocks = other.blocks
      then
        if self.nonces = other.nonces
        then
          if self.released = other.released
          then ok (self.void = other.void)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_cores::coordinator::{impl core::cmp::PartialEq<nunatak_cores::coordinator::Counts> for nunatak_cores::coordinator::Counts}]
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Counts.Insts.CoreCmpPartialEqCounts : core.cmp.PartialEq
  coordinator.Counts coordinator.Counts := {
  eq := coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [nunatak_cores::coordinator::{impl core::cmp::Eq for nunatak_cores::coordinator::Counts}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::coordinator::{impl core::cmp::Eq for nunatak_cores::coordinator::Counts}]
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.Counts.Insts.CoreCmpEq : core.cmp.Eq coordinator.Counts := {
  partialEqInst := coordinator.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq :=
    coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_cores::coordinator::head]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.head
  (out : alloc.vec.Vec Std.U8) (kind : Std.U8) (batch1 : Array Std.U8 64#usize)
  (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out kind
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) batch1
      { «end» := 8#usize }
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let i ← lift (UScalar.cast .U8 k)
  alloc.vec.Vec.push out2 i

/-- [nunatak_cores::coordinator::listed]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.listed_loop.body
  (names : Slice items.Name) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize names i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) n.batch
        { «end» := 8#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let n1 ← Slice.index_usize names i
    let i1 ← lift (UScalar.cast .U16 n1.index)
    let a ← lift (core.num.U16.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [nunatak_cores::coordinator::listed]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.listed_loop
  (iter : core.ops.range.Range Std.Usize) (names : Slice items.Name)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.listed_loop.body names iter1 out1)
    (iter, out)

/-- [nunatak_cores::coordinator::listed]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.listed
  (names : Slice items.Name) (most : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len names
  let i1 ← if i < most
           then ok (Slice.len names)
           else ok most
  coordinator.listed_loop { start := 0#usize, «end» := i1 } names
    (alloc.vec.Vec.new Std.U8)

/-- [nunatak_cores::coordinator::sized]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.sized_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let v ← Slice.index_usize messages i
    let i1 := alloc.vec.Vec.len v
    ok (cont (iter1, good && (i1 = len)))

/-- [nunatak_cores::coordinator::sized]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.sized_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => coordinator.sized_loop.body messages len iter1
      good1)
    (iter, good)

/-- [nunatak_cores::coordinator::sized]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.sized
  (messages : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (len : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len messages
  let i1 := Slice.len messages
  coordinator.sized_loop { start := 0#usize, «end» := i1 } messages len (i =
    count)

/-- [nunatak_cores::coordinator::lists]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.lists_loop.body
  (batches : Slice (Array Std.U8 64#usize)) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let a ← Slice.index_usize batches b
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a batch1
    ok (cont (iter1, out || b1))

/-- [nunatak_cores::coordinator::lists]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.lists_loop
  (iter : core.ops.range.Range Std.Usize)
  (batches : Slice (Array Std.U8 64#usize)) (batch1 : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.lists_loop.body batches batch1 iter1
      out1)
    (iter, out)

/-- [nunatak_cores::coordinator::lists]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.lists
  (batches : Slice (Array Std.U8 64#usize)) (batch1 : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len batches
  coordinator.lists_loop { start := 0#usize, «end» := i } batches batch1 false

/-- [nunatak_cores::coordinator::carry]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.carry_loop.body
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (names : alloc.vec.Vec (Option items.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    coordinator.Known) × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    (alloc.vec.Vec (Option items.Name))) ((alloc.vec.Vec (Option items.Name)) ×
    (Slice coordinator.Known) × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (names, items1, batches))
  | some i =>
    let k ← Slice.index_usize items1 i
    let k1 ← Slice.index_usize items1 i
    let k2 ← Slice.index_usize items1 i
    let free ←
      pool.State.Insts.CoreCmpPartialEqState.eq k2.state pool.State.Free
    let s := alloc.vec.Vec.deref batches
    let listed ← coordinator.lists s k.name.batch
    if free
    then
      let o1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          items.Name)) names k1.part
      let b := core.option.Option.is_none o1
      if b
      then
        if listed
        then
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option items.Name)) names k1.part
          let (k3, index_mut_back1) ← Slice.index_mut_usize items1 i
          let names1 := index_mut_back (some k.name)
          let s1 := index_mut_back1 { k3 with state := pool.State.Locked }
          ok (cont (iter1, s1, batches, names1))
        else
          let i1 := alloc.vec.Vec.len batches
          if i1 < 255#usize
          then
            let batches1 ← alloc.vec.Vec.push batches k.name.batch
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option items.Name)) names k1.part
            let (k3, index_mut_back1) ← Slice.index_mut_usize items1 i
            let names1 := index_mut_back (some k.name)
            let s1 := index_mut_back1 { k3 with state := pool.State.Locked }
            ok (cont (iter1, s1, batches1, names1))
          else ok (cont (iter1, items1, batches, names))
      else ok (cont (iter1, items1, batches, names))
    else ok (cont (iter1, items1, batches, names))

/-- [nunatak_cores::coordinator::carry]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.carry_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (names : alloc.vec.Vec (Option items.Name)) :
  Result ((alloc.vec.Vec (Option items.Name)) × (Slice coordinator.Known) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, items2, batches1, names1) => coordinator.carry_loop.body iter1
      items2 batches1 names1)
    (iter, items1, batches, names)

/-- [nunatak_cores::coordinator::carry]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.carry
  (items1 : Slice coordinator.Known)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) (parts : Std.Usize) :
  Result ((alloc.vec.Vec (Option items.Name)) × (Slice coordinator.Known) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let names ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      items.Name.Insts.CoreCloneClone) none parts
  let i := Slice.len items1
  coordinator.carry_loop { start := 0#usize, «end» := i } items1 batches names

/-- [nunatak_cores::coordinator::made_in]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.made_in_loop.body
  (items1 : Slice coordinator.Known) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize items1 i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 k.name.batch
        batch1
    ok (cont (iter1, out || b))

/-- [nunatak_cores::coordinator::made_in]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.made_in_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (batch1 : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.made_in_loop.body items1 batch1 iter1
      out1)
    (iter, out)

/-- [nunatak_cores::coordinator::made_in]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.made_in
  (items1 : Slice coordinator.Known) (batch1 : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len items1
  coordinator.made_in_loop { start := 0#usize, «end» := i } items1 batch1 false

/-- [nunatak_cores::coordinator::ready_in]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.ready_in_loop.body
  (ready : Slice coordinator.Ready) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ← Slice.index_usize ready i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.batch batch1
    ok (cont (iter1, out || b))

/-- [nunatak_cores::coordinator::ready_in]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.ready_in_loop
  (iter : core.ops.range.Range Std.Usize) (ready : Slice coordinator.Ready)
  (batch1 : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.ready_in_loop.body ready batch1 iter1
      out1)
    (iter, out)

/-- [nunatak_cores::coordinator::ready_in]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.ready_in
  (ready : Slice coordinator.Ready) (batch1 : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len ready
  coordinator.ready_in_loop { start := 0#usize, «end» := i } ready batch1 false

/-- [nunatak_cores::coordinator::flies_in]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.flies_in
  (live : Option coordinator.Live) (batch1 : Array Std.U8 64#usize) :
  Result Bool
  := do
  match live with
  | none => ok false
  | some live1 =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 live1.of.batch
      batch1

/-- [nunatak_cores::coordinator::find]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.find_loop.body
  (items1 : Slice coordinator.Known) («name» : items.Name)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize items1 i
    let b ← items.Name.Insts.CoreCmpPartialEqName.eq k.name «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [nunatak_cores::coordinator::find]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.find_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  («name» : items.Name) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.find_loop.body items1 «name» iter1 out1)
    (iter, out)

/-- [nunatak_cores::coordinator::find]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.find
  (items1 : Slice coordinator.Known) («name» : items.Name) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len items1
  coordinator.find_loop { start := 0#usize, «end» := i } items1 «name» none

/-- [nunatak_cores::coordinator::recall]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.recall_loop.body
  (items1 : Slice coordinator.Known) (batches : Slice (Array Std.U8 64#usize))
  («name» : items.Name) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rids : Slice (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    64#usize))) (Slice (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rids)
  | some b =>
    let a ← Slice.index_usize batches b
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a «name».batch
    if b1
    then
      let k ← Slice.index_usize items1 «at»
      let s ← Slice.update rids b k.rid
      ok (cont (iter1, s))
    else ok (cont (iter1, rids))

/-- [nunatak_cores::coordinator::recall]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.recall_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (batches : Slice (Array Std.U8 64#usize))
  (rids : Slice (Array Std.U8 64#usize)) («name» : items.Name)
  («at» : Std.Usize) :
  Result (Slice (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, rids1) => coordinator.recall_loop.body items1 batches «name»
      «at» iter1 rids1)
    (iter, rids)

/-- [nunatak_cores::coordinator::recall]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.recall
  (items1 : Slice coordinator.Known) («name» : Option items.Name)
  (part : Std.Usize) (batches : Slice (Array Std.U8 64#usize))
  (rids : Slice (Array Std.U8 64#usize))
  (g : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((Slice (Array Std.U8 64#usize)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  match «name» with
  | none => ok (rids, g)
  | some name1 =>
    let o ← coordinator.find items1 name1
    match o with
    | none => ok (rids, g)
    | some «at» =>
      let i := Slice.len batches
      let rids1 ←
        coordinator.recall_loop { start := 0#usize, «end» := i } items1 batches
          rids name1 «at»
      if part = 0#usize
      then
        let k ← Slice.index_usize items1 «at»
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 k.g
        let g1 ← alloc.vec.Vec.push g v
        ok (rids1, g1)
      else ok (rids1, g)

/-- [nunatak_cores::coordinator::held]: loop body 1:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.held_loop0_loop0.body
  (items1 : Slice coordinator.Known)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (rids : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8 64#usize)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, rids))
  | some part =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        items.Name)) v1 part
    let s := alloc.vec.Vec.deref batches
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rids)
    let (s2, g1) ← coordinator.recall items1 o1 part s s1 g
    let rids1 := deref_mut_back s2
    ok (cont (iter1, g1, rids1))

/-- [nunatak_cores::coordinator::held]: loop 1:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.held_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (g : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (rids : alloc.vec.Vec (Array Std.U8 64#usize)) (k : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)))
  := do
  loop
    (fun (iter1, g1, rids1) => coordinator.held_loop0_loop0.body items1 v
      batches k iter1 g1 rids1)
    (iter, g, rids)

/-- [nunatak_cores::coordinator::held]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.held_loop0.body
  (items1 : Slice coordinator.Known)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (rids : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8 64#usize)))
    ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rids, g))
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let i := alloc.vec.Vec.len v1
    let (g1, rids1) ←
      coordinator.held_loop0_loop0 { start := 0#usize, «end» := i } items1 v
        batches g rids k
    ok (cont (iter1, g1, rids1))

/-- [nunatak_cores::coordinator::held]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.held_loop0
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (g : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (rids : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, g1, rids1) => coordinator.held_loop0.body items1 v batches
      iter1 g1 rids1)
    (iter, g, rids)

/-- [nunatak_cores::coordinator::held]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.held
  (items1 : Slice coordinator.Known) (order : items.Order) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  let batches ← items.Order.batches order
  let rids ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize
      core.clone.CloneU8) batches
  let i := alloc.vec.Vec.len order.attempts
  coordinator.held_loop0 { start := 0#usize, «end» := i } items1 order.attempts
    batches (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) rids

/-- [nunatak_cores::coordinator::carried]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.carried_loop.body
  (parts : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (items1 : Slice coordinator.Known)
  (out : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    coordinator.Known) × (alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) ((alloc.vec.Vec (alloc.vec.Vec
    (Option items.Name))) × (Slice coordinator.Known)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, items1))
  | some _ =>
    let (v, items2, batches1) ← coordinator.carry items1 batches parts
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, items2, out1, batches1))

/-- [nunatak_cores::coordinator::carried]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.carried_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (parts : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) × (Slice
    coordinator.Known))
  := do
  loop
    (fun (iter1, items2, out1, batches1) => coordinator.carried_loop.body parts
      iter1 items2 out1 batches1)
    (iter, items1, out, batches)

/-- [nunatak_cores::coordinator::carried]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.carried
  (items1 : Slice coordinator.Known) (attempts : Std.Usize) (parts : Std.Usize)
  :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) × (Slice
    coordinator.Known))
  := do
  coordinator.carried_loop { start := 0#usize, «end» := attempts } items1 parts
    (alloc.vec.Vec.new (alloc.vec.Vec (Option items.Name))) (alloc.vec.Vec.new
    (Array Std.U8 64#usize))

/-- [nunatak_cores::coordinator::digests]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.digests_loop.body
  (salts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let v ← Slice.index_usize salts i
    let s1 := alloc.vec.Vec.deref v
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [nunatak_cores::coordinator::digests]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.digests_loop
  (iter : core.ops.range.Range Std.Usize)
  (salts : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => coordinator.digests_loop.body salts iter1 out1)
    (iter, out)

/-- [nunatak_cores::coordinator::digests]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.digests
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len salts
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let i1 := Slice.len salts
  coordinator.digests_loop { start := 0#usize, «end» := i1 } salts out

/-- [nunatak_cores::coordinator::rounding]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.rounding_loop.body
  (index : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (seen : Slice (Std.Usize × (alloc.vec.Vec Std.U8)))
  (g : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Std.Usize ×
    (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8)
    × (Slice (Std.Usize × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, seen))
  | some i =>
    let (i1, _) ← Slice.index_usize seen i
    if i1 = index
    then
      let ((i2, v), index_mut_back) ← Slice.index_mut_usize seen i
      let (g1, v1) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
      let s := index_mut_back (i2, v1)
      ok (cont (iter1, s, g1))
    else ok (cont (iter1, seen, g))

/-- [nunatak_cores::coordinator::rounding]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.rounding_loop
  (iter : core.ops.range.Range Std.Usize)
  (seen : Slice (Std.Usize × (alloc.vec.Vec Std.U8))) (index : Std.Usize)
  (g : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (Slice (Std.Usize × (alloc.vec.Vec
    Std.U8))))
  := do
  loop
    (fun (iter1, seen1, g1) => coordinator.rounding_loop.body index iter1 seen1
      g1)
    (iter, seen, g)

/-- [nunatak_cores::coordinator::rounding]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.rounding
  (seen : Slice (Std.Usize × (alloc.vec.Vec Std.U8))) (index : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (Slice (Std.Usize × (alloc.vec.Vec
    Std.U8))))
  := do
  let i := Slice.len seen
  coordinator.rounding_loop { start := 0#usize, «end» := i } seen index
    (alloc.vec.Vec.new Std.U8)

/-- [nunatak_cores::coordinator::remove]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.remove
  (items1 : alloc.vec.Vec coordinator.Known) («name» : items.Name)
  (list : alloc.vec.Vec items.Name) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name))
  := do
  let s := alloc.vec.Vec.deref items1
  let o ← coordinator.find s «name»
  match o with
  | none => ok (items1, list)
  | some «at» =>
    let (k, items2) ← alloc.vec.Vec.swap_remove Global items1 «at»
    let list1 ← alloc.vec.Vec.push list k.name
    ok (items2, list1)

/-- [nunatak_cores::coordinator::remove_all]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.remove_all_loop.body
  (names : Slice items.Name) (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec items.Name)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec items.Name)) ((alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec items.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (items1, list))
  | some i =>
    let n ← Slice.index_usize names i
    let (items2, list1) ← coordinator.remove items1 n list
    ok (cont (iter1, items2, list1))

/-- [nunatak_cores::coordinator::remove_all]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.remove_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (names : Slice items.Name)
  (list : alloc.vec.Vec items.Name) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name))
  := do
  loop
    (fun (iter1, items2, list1) => coordinator.remove_all_loop.body names iter1
      items2 list1)
    (iter, items1, list)

/-- [nunatak_cores::coordinator::remove_all]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.remove_all
  (items1 : alloc.vec.Vec coordinator.Known) (names : Slice items.Name)
  (list : alloc.vec.Vec items.Name) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name))
  := do
  let i := Slice.len names
  coordinator.remove_all_loop { start := 0#usize, «end» := i } items1 names
    list

/-- [nunatak_cores::coordinator::list_unknown]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.list_unknown_loop.body
  (items1 : Slice coordinator.Known) (names : Slice items.Name)
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec items.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Name)) (alloc.vec.Vec items.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some i =>
    let n ← Slice.index_usize names i
    let o1 ← coordinator.find items1 n
    let b := core.option.Option.is_none o1
    if b
    then
      let n1 ← Slice.index_usize names i
      let list1 ← alloc.vec.Vec.push list n1
      ok (cont (iter1, list1))
    else ok (cont (iter1, list))

/-- [nunatak_cores::coordinator::list_unknown]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.list_unknown_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (names : Slice items.Name) (list : alloc.vec.Vec items.Name) :
  Result (alloc.vec.Vec items.Name)
  := do
  loop
    (fun (iter1, list1) => coordinator.list_unknown_loop.body items1 names
      iter1 list1)
    (iter, list)

/-- [nunatak_cores::coordinator::list_unknown]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.list_unknown
  (items1 : Slice coordinator.Known) (names : Slice items.Name)
  (list : alloc.vec.Vec items.Name) :
  Result (alloc.vec.Vec items.Name)
  := do
  let i := Slice.len names
  coordinator.list_unknown_loop { start := 0#usize, «end» := i } items1 names
    list

/-- [nunatak_cores::coordinator::waits]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.waits (live : Option coordinator.Live) : Result Bool := do
  match live with
  | none => ok false
  | some live1 => alloc.vec.Vec.is_empty Global live1.common

/-- [nunatak_cores::coordinator::remove_locked]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.remove_locked_loop.body
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec items.Name)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec
    items.Name) × Std.Usize) ((alloc.vec.Vec coordinator.Known) ×
    (alloc.vec.Vec items.Name)))
  := do
  let i := alloc.vec.Vec.len items1
  if «at» < i
  then
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) items1 «at»
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq k.state pool.State.Locked
    if b
    then
      let (k1, items2) ← alloc.vec.Vec.swap_remove Global items1 «at»
      let list1 ← alloc.vec.Vec.push list k1.name
      ok (cont (items2, list1, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (items1, list, at1))
  else ok (done (items1, list))

/-- [nunatak_cores::coordinator::remove_locked]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.remove_locked_loop
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec items.Name)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name))
  := do
  loop
    (fun (items2, list1, at1) => coordinator.remove_locked_loop.body items2
      list1 at1)
    (items1, list, «at»)

/-- [nunatak_cores::coordinator::remove_locked]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.remove_locked
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec items.Name)
  :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name))
  := do
  coordinator.remove_locked_loop items1 list 0#usize

/-- [nunatak_cores::coordinator::forget]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.forget_loop.body
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec items.Name)
  :
  Result (ControlFlow ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec
    items.Name)) ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec
    items.Name)))
  := do
  let (o, items2) ← alloc.vec.Vec.pop Global items1
  match o with
  | none => ok (done (items2, list))
  | some item =>
    let list1 ← alloc.vec.Vec.push list item.name
    ok (cont (items2, list1))

/-- [nunatak_cores::coordinator::forget]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.forget_loop
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec items.Name)
  :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name))
  := do
  loop
    (fun (items2, list1) => coordinator.forget_loop.body items2 list1)
    (items1, list)

/-- [nunatak_cores::coordinator::forget]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.forget
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec items.Name)
  :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name))
  := do
  coordinator.forget_loop items1 list

/-- [nunatak_cores::coordinator::hold]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.hold
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec items.Name)
  (work : coordinator.Work) (seen : items.Seen) (k : Std.Usize)
  (part : Std.Usize) :
  Result (items.Name × (alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec
    items.Name) × items.Seen)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Option items.Name))) work.order.attempts k
  let parts := alloc.vec.Vec.len v
  let (void, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool ×
      (alloc.vec.Vec Std.U32))) seen.attempts k
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Option items.Name))) work.order.attempts k
  let old ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      items.Name)) v1 part
  let i ← k * parts
  let i1 ← i + part
  let «name» ←
    lift (core.option.Option.unwrap_or old
      ({ batch := seen.digest, index := i1 } : items.Name))
  let b := core.option.Option.is_none old
  let (items2, v2, name1) ←
    if b
    then
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seen.g)
      let (g, s1) ← coordinator.rounding s «name».index
      let items3 ←
        alloc.vec.Vec.push items1
          ({ «name», rid := work.rid, part, g, state := pool.State.Free } :
          coordinator.Known)
      let v3 := deref_mut_back s1
      ok (items3, v3, «name»)
    else ok (items1, seen.g, «name»)
  if void
  then
    if part > 0#usize
    then
      let (items3, spent1) ← coordinator.remove items2 name1 spent
      ok (name1, items3, spent1, { seen with g := v2 })
    else
      let s := alloc.vec.Vec.deref items2
      let o ← coordinator.find s name1
      match o with
      | none => ok (name1, items2, spent, { seen with g := v2 })
      | some «at» =>
        let (k1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            coordinator.Known) items2 «at»
        let items3 := index_mut_back { k1 with state := pool.State.Free }
        ok (name1, items3, spent, { seen with g := v2 })
  else
    let s := alloc.vec.Vec.deref items2
    let o ← coordinator.find s name1
    match o with
    | none => ok (name1, items2, spent, { seen with g := v2 })
    | some «at» =>
      let (k1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Known) items2 «at»
      let items3 :=
        index_mut_back { k1 with state := (pool.State.Bound seen.digest k) }
      ok (name1, items3, spent, { seen with g := v2 })

/-- [nunatak_cores::coordinator::hold_parts]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.hold_parts_loop.body
  (o : Option batch.Watch) (i : Std.U32) (i1 : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (a : Array Std.U8 64#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec items.Name)
  (seen : items.Seen) (names : alloc.vec.Vec items.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec items.Name) × items.Seen ×
    (alloc.vec.Vec items.Name)) ((alloc.vec.Vec items.Name) × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec items.Name) × items.Seen))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (names, items1, spent, seen))
  | some part =>
    let (n, items2, spent1, seen1) ←
      coordinator.hold items1 spent
        {
          watch := o,
          order := { signers := i, approvers := i1, attempts := v },
          rid := a
        } seen k part
    let names1 ← alloc.vec.Vec.push names n
    ok (cont (iter1, items2, spent1, seen1, names1))

/-- [nunatak_cores::coordinator::hold_parts]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.hold_parts_loop
  (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec items.Name)
  (o : Option batch.Watch) (i : Std.U32) (i1 : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (a : Array Std.U8 64#usize) (seen : items.Seen) (k : Std.Usize)
  (names : alloc.vec.Vec items.Name) :
  Result ((alloc.vec.Vec items.Name) × (alloc.vec.Vec coordinator.Known) ×
    (alloc.vec.Vec items.Name) × items.Seen)
  := do
  loop
    (fun (iter1, items2, spent1, seen1, names1) =>
      coordinator.hold_parts_loop.body o i i1 v a k iter1 items2 spent1 seen1
      names1)
    (iter, items1, spent, seen, names)

/-- [nunatak_cores::coordinator::hold_parts]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.hold_parts
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec items.Name)
  (work : coordinator.Work) (seen : items.Seen) (k : Std.Usize) :
  Result ((alloc.vec.Vec items.Name) × (alloc.vec.Vec coordinator.Known) ×
    (alloc.vec.Vec items.Name) × items.Seen)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Option items.Name))) work.order.attempts k
  let i := alloc.vec.Vec.len v
  coordinator.hold_parts_loop { start := 0#usize, «end» := i } items1 spent
    work.watch work.order.signers work.order.approvers work.order.attempts
    work.rid seen k (alloc.vec.Vec.new items.Name)

/-- [nunatak_cores::coordinator::hold_all]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.hold_all_loop.body
  (o : Option batch.Watch) (i : Std.U32) (i1 : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (a : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec items.Name)
  (seen : items.Seen) (all : alloc.vec.Vec items.Name)
  (new : alloc.vec.Vec coordinator.Ready) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec items.Name) × items.Seen ×
    (alloc.vec.Vec items.Name) × (alloc.vec.Vec coordinator.Ready))
    ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name) ×
    items.Seen × (alloc.vec.Vec items.Name) × (alloc.vec.Vec
    coordinator.Ready)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (items1, spent, seen, all, new))
  | some k =>
    let (names, items2, spent1, seen1) ←
      coordinator.hold_parts items1 spent
        {
          watch := o,
          order := { signers := i, approvers := i1, attempts := v },
          rid := a
        } seen k
    let s := alloc.vec.Vec.deref names
    let all1 ←
      alloc.vec.Vec.extend_from_slice items.Name.Insts.CoreCloneClone all s
    let (b, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool ×
        (alloc.vec.Vec Std.U32))) seen1.attempts k
    if b
    then ok (cont (iter1, items2, spent1, seen1, all1, new))
    else
      let ((b1, v1), index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Bool ×
          (alloc.vec.Vec Std.U32))) seen1.attempts k
      let (difference, v2) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) v1
      let new1 ←
        alloc.vec.Vec.push new ({ batch := seen1.digest, k, names, difference }
          : coordinator.Ready)
      let v3 := index_mut_back (b1, v2)
      ok (cont (iter1, items2, spent1, { seen1 with attempts := v3 }, all1,
        new1))

/-- [nunatak_cores::coordinator::hold_all]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.hold_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec items.Name)
  (o : Option batch.Watch) (i : Std.U32) (i1 : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (a : Array Std.U8 64#usize) (seen : items.Seen)
  (all : alloc.vec.Vec items.Name) (new : alloc.vec.Vec coordinator.Ready) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name) ×
    items.Seen × (alloc.vec.Vec items.Name) × (alloc.vec.Vec
    coordinator.Ready))
  := do
  loop
    (fun (iter1, items2, spent1, seen1, all1, new1) =>
      coordinator.hold_all_loop.body o i i1 v a iter1 items2 spent1 seen1 all1
      new1)
    (iter, items1, spent, seen, all, new)

/-- [nunatak_cores::coordinator::hold_all]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.hold_all
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec items.Name)
  (work : coordinator.Work) (seen : items.Seen) :
  Result (((alloc.vec.Vec items.Name) × (alloc.vec.Vec coordinator.Ready)) ×
    (alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name) ×
    items.Seen)
  := do
  let i := alloc.vec.Vec.len work.order.attempts
  let (items2, spent1, seen1, all, new) ←
    coordinator.hold_all_loop { start := 0#usize, «end» := i } items1 spent
      work.watch work.order.signers work.order.approvers work.order.attempts
      work.rid seen (alloc.vec.Vec.new items.Name) (alloc.vec.Vec.new
      coordinator.Ready)
  ok ((all, new), items2, spent1, seen1)

/-- [nunatak_cores::coordinator::pour]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.pour_loop.body
  {T : Type} («from» : alloc.vec.Vec T) («to» : alloc.vec.Vec T) :
  Result (ControlFlow ((alloc.vec.Vec T) × (alloc.vec.Vec T)) ((alloc.vec.Vec
    T) × (alloc.vec.Vec T)))
  := do
  let (o, from1) ← alloc.vec.Vec.pop Global «from»
  match o with
  | none => ok (done (from1, «to»))
  | some entry =>
    let to1 ← alloc.vec.Vec.push «to» entry
    ok (cont (from1, to1))

/-- [nunatak_cores::coordinator::pour]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.pour_loop
  {T : Type} («from» : alloc.vec.Vec T) («to» : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (from1, to1) => coordinator.pour_loop.body from1 to1)
    («from», «to»)

/-- [nunatak_cores::coordinator::pour]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.pour
  {T : Type} («from» : alloc.vec.Vec T) («to» : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  coordinator.pour_loop «from» «to»

/-- [nunatak_cores::coordinator::last]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.last_loop.body
  {T : Type} (count : Std.Usize) (list : alloc.vec.Vec T)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((alloc.vec.Vec T) × (alloc.vec.Vec T)) ((alloc.vec.Vec
    T) × (alloc.vec.Vec T)))
  := do
  let i := alloc.vec.Vec.len out
  if i < count
  then
    let (o, list1) ← alloc.vec.Vec.pop Global list
    match o with
    | none => ok (done (out, list1))
    | some entry =>
      let out1 ← alloc.vec.Vec.push out entry
      ok (cont (list1, out1))
  else ok (done (out, list))

/-- [nunatak_cores::coordinator::last]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.last_loop
  {T : Type} (list : alloc.vec.Vec T) (count : Std.Usize)
  (out : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (list1, out1) => coordinator.last_loop.body count list1 out1)
    (list, out)

/-- [nunatak_cores::coordinator::last]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.last
  {T : Type} (list : alloc.vec.Vec T) (count : Std.Usize) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  coordinator.last_loop list count (alloc.vec.Vec.new T)

/-- [nunatak_cores::coordinator::above]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.above_loop.body
  {T : Type} («at» : Std.Usize) (list : alloc.vec.Vec T)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((alloc.vec.Vec T) × (alloc.vec.Vec T)) ((alloc.vec.Vec
    T) × (alloc.vec.Vec T)))
  := do
  let i := alloc.vec.Vec.len list
  if i > «at»
  then
    let (o, list1) ← alloc.vec.Vec.pop Global list
    match o with
    | none => ok (done (out, list1))
    | some entry =>
      let out1 ← alloc.vec.Vec.push out entry
      ok (cont (list1, out1))
  else ok (done (out, list))

/-- [nunatak_cores::coordinator::above]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.above_loop
  {T : Type} (list : alloc.vec.Vec T) («at» : Std.Usize)
  (out : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (list1, out1) => coordinator.above_loop.body «at» list1 out1)
    (list, out)

/-- [nunatak_cores::coordinator::above]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.above
  {T : Type} (list : alloc.vec.Vec T) («at» : Std.Usize) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  coordinator.above_loop list «at» (alloc.vec.Vec.new T)

/-- [nunatak_cores::coordinator::others]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.others_loop.body
  (batch1 : Array Std.U8 64#usize) (ready : alloc.vec.Vec coordinator.Ready)
  (kept : alloc.vec.Vec coordinator.Ready) :
  Result (ControlFlow ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec
    coordinator.Ready)) ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec
    coordinator.Ready)))
  := do
  let (o, ready1) ← alloc.vec.Vec.pop Global ready
  match o with
  | none => ok (done (kept, ready1))
  | some next =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 next.batch
        batch1
    if b
    then let kept1 ← alloc.vec.Vec.push kept next
         ok (cont (ready1, kept1))
    else ok (cont (ready1, kept))

/-- [nunatak_cores::coordinator::others]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.others_loop
  (ready : alloc.vec.Vec coordinator.Ready) (batch1 : Array Std.U8 64#usize)
  (kept : alloc.vec.Vec coordinator.Ready) :
  Result ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec
    coordinator.Ready))
  := do
  loop
    (fun (ready1, kept1) => coordinator.others_loop.body batch1 ready1 kept1)
    (ready, kept)

/-- [nunatak_cores::coordinator::others]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_cores.coordinator.others
  (ready : alloc.vec.Vec coordinator.Ready) (batch1 : Array Std.U8 64#usize) :
  Result ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec
    coordinator.Ready))
  := do
  coordinator.others_loop ready batch1 (alloc.vec.Vec.new coordinator.Ready)

/-- [nunatak_cores::coordinator::free]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.free_loop.body
  (batch1 : Array Std.U8 64#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    coordinator.Known)) (Slice coordinator.Known))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done items1)
  | some i =>
    let k1 ← Slice.index_usize items1 i
    let b ←
      pool.State.Insts.CoreCmpPartialEqState.eq k1.state (pool.State.Bound
        batch1 k)
    if b
    then
      let (k2, index_mut_back) ← Slice.index_mut_usize items1 i
      let s := index_mut_back { k2 with state := pool.State.Free }
      ok (cont (iter1, s))
    else ok (cont (iter1, items1))

/-- [nunatak_cores::coordinator::free]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.free_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (batch1 : Array Std.U8 64#usize) (k : Std.Usize) :
  Result (Slice coordinator.Known)
  := do
  loop
    (fun (iter1, items2) => coordinator.free_loop.body batch1 k iter1 items2)
    (iter, items1)

/-- [nunatak_cores::coordinator::free]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.free
  (items1 : Slice coordinator.Known) (batch1 : Array Std.U8 64#usize)
  (k : Std.Usize) :
  Result (Slice coordinator.Known)
  := do
  let i := Slice.len items1
  coordinator.free_loop { start := 0#usize, «end» := i } items1 batch1 k

/-- [nunatak_cores::coordinator::xor]: loop body 1:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.xor_loop0_loop0.body
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize answers j
    let i1 ← «at» + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i
    let i4 ← lift (i3 ^^^ i2)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [nunatak_cores::coordinator::xor]: loop 1:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.xor_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.xor_loop0_loop0.body answers «at» j iter1
      out1)
    (iter, out)

/-- [nunatak_cores::coordinator::xor]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.xor_loop0.body
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      coordinator.xor_loop0_loop0 { start := 0#usize, «end» := len } answers
        «at» out j
    ok (cont (iter1, out1))

/-- [nunatak_cores::coordinator::xor]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.xor_loop0
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.xor_loop0.body answers «at» len iter1
      out1)
    (iter, out)

/-- [nunatak_cores::coordinator::xor]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.xor
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (len : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let i := Slice.len answers
  coordinator.xor_loop0 { start := 0#usize, «end» := i } answers «at» len out

/-- [nunatak_cores::coordinator::add_residues]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.add_residues_loop.body
  (part : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let i ← Slice.index_usize sums l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) part
        l
    let i2 ← mldsa.ring.add i i1
    let s ← Slice.update sums l i2
    ok (cont (iter1, s))

/-- [nunatak_cores::coordinator::add_residues]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.add_residues_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32)
  (part : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1) => coordinator.add_residues_loop.body part iter1 sums1)
    (iter, sums)

/-- [nunatak_cores::coordinator::add_residues]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.add_residues
  (sums : Slice Std.U32) (b : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32))
  := do
  let i := Slice.len sums
  let r ← seed_engine.wire.take_residues b i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len sums
    let sums1 ←
      coordinator.add_residues_loop { start := 0#usize, «end» := i1 } sums val
    ok (core.result.Result.Ok (), sums1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, sums)

/-- [nunatak_cores::coordinator::sum]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.sum_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec Std.U32) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, good))
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let v ← Slice.index_usize answers j
    let i ← seed_engine.wire.bytes count 23#usize
    let i1 ← «at» + i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i1 }
    let (r, s2) ← coordinator.add_residues s s1
    let b ← core.result.Result.is_ok r
    let sums1 := deref_mut_back s2
    ok (cont (iter1, sums1, good && b))

/-- [nunatak_cores::coordinator::sum]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) (sums : alloc.vec.Vec Std.U32) (good : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, sums1, good1) => coordinator.sum_loop.body answers «at» count
      iter1 sums1 good1)
    (iter, sums, good)

/-- [nunatak_cores::coordinator::sum]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.sum
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) seed_engine.Abort)
  := do
  let sums ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
  let i := Slice.len answers
  let (sums1, good) ←
    coordinator.sum_loop { start := 0#usize, «end» := i } answers «at» count
      sums true
  if good
  then ok (core.result.Result.Ok sums1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [nunatak_cores::coordinator::add_values]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.add_values_loop.body
  (bits : Std.Usize) (part : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let i ← Slice.index_usize sums l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) part
        l
    let i2 ← i + i1
    let i3 ← 1#u32 <<< bits
    let i4 ← i3 - 1#u32
    let i5 ← lift (i2 &&& i4)
    let s ← Slice.update sums l i5
    ok (cont (iter1, s))

/-- [nunatak_cores::coordinator::add_values]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.add_values_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32)
  (bits : Std.Usize) (part : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1) => coordinator.add_values_loop.body bits part iter1
      sums1)
    (iter, sums)

/-- [nunatak_cores::coordinator::add_values]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.add_values
  (sums : Slice Std.U32) (b : Slice Std.U8) (bits : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32))
  := do
  let i := Slice.len sums
  let r ← seed_engine.wire.take_values b i bits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len sums
    let sums1 ←
      coordinator.add_values_loop { start := 0#usize, «end» := i1 } sums bits
        val
    ok (core.result.Result.Ok (), sums1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, sums)

/-- [nunatak_cores::coordinator::released]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.released_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8)) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U32)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, good))
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let v ← Slice.index_usize answers j
    let s1 := alloc.vec.Vec.deref v
    let (r, s2) ← coordinator.add_values s s1 bits
    let b ← core.result.Result.is_ok r
    let sums1 := deref_mut_back s2
    ok (cont (iter1, sums1, good && b))

/-- [nunatak_cores::coordinator::released]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.released_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (bits : Std.Usize)
  (sums : alloc.vec.Vec Std.U32) (good : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, sums1, good1) => coordinator.released_loop.body answers bits
      iter1 sums1 good1)
    (iter, sums, good)

/-- [nunatak_cores::coordinator::released]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.released
  (answers : Slice (alloc.vec.Vec Std.U8)) (bits : Option Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) seed_engine.Abort)
  := do
  match bits with
  | none => coordinator.sum answers 0#usize profile.NONCE
  | some bits1 =>
    let sums ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.NONCE
    let i := Slice.len answers
    let (sums1, good) ←
      coordinator.released_loop { start := 0#usize, «end» := i } answers bits1
        sums true
    if good
    then ok (core.result.Result.Ok sums1)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [nunatak_cores::coordinator::add_tags]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.add_tags
  (sums : Slice (seed_engine.fq.F × seed_engine.k.K)) (v : Std.Usize)
  (part : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice
    (seed_engine.fq.F × seed_engine.k.K)))
  := do
  let (f, _) ← Slice.index_usize sums v
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) part { «end» := 32#usize }
  let r ← seed_engine.wire.take_f s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let f1 ← seed_engine.fq.F.plus f val
    let (_, k) ← Slice.index_usize sums v
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
        { start := 32#usize }
    let k1 ← seed_engine.k.K.decode s1
    let k2 ← seed_engine.k.K.plus k k1
    let sums1 ← Slice.update sums v (f1, k2)
    ok (core.result.Result.Ok (), sums1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, sums)

/-- [nunatak_cores::coordinator::tags]: loop body 1:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.tags_loop0_loop0.body
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.fq.F × seed_engine.k.K)) × Bool) ((alloc.vec.Vec
    (seed_engine.fq.F × seed_engine.k.K)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, good))
  | some o1 =>
    let v ← if o1 < j
            then ok o1
            else o1 + 1#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let v1 ← Slice.index_usize answers j
    let i ← 64#usize * o1
    let i1 ← «at» + i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := i1 }
    let (r, s2) ← coordinator.add_tags s v s1
    let b ← core.result.Result.is_ok r
    let sums1 := deref_mut_back s2
    ok (cont (iter1, sums1, good && b))

/-- [nunatak_cores::coordinator::tags]: loop 1:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.tags_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) (good : Bool)
  (j : Std.Usize) :
  Result ((alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) × Bool)
  := do
  loop
    (fun (iter1, sums1, good1) => coordinator.tags_loop0_loop0.body answers
      «at» j iter1 sums1 good1)
    (iter, sums, good)

/-- [nunatak_cores::coordinator::tags]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.tags_loop0.body
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.fq.F × seed_engine.k.K)) × Bool) ((alloc.vec.Vec
    (seed_engine.fq.F × seed_engine.k.K)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, good))
  | some j =>
    let i ← t - 1#usize
    let (sums1, good1) ←
      coordinator.tags_loop0_loop0 { start := 0#usize, «end» := i } answers
        «at» sums good j
    ok (cont (iter1, sums1, good1))

/-- [nunatak_cores::coordinator::tags]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.tags_loop0
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (t : Std.Usize)
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) (good : Bool) :
  Result ((alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) × Bool)
  := do
  loop
    (fun (iter1, sums1, good1) => coordinator.tags_loop0.body answers «at» t
      iter1 sums1 good1)
    (iter, sums, good)

/-- [nunatak_cores::coordinator::tags]: loop body 2:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.tags_loop1.body
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out v
    let (f, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.fq.F × seed_engine.k.K)) sums v
    let v2 ← seed_engine.wire.put_f v1 f
    let (_, k) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.fq.F × seed_engine.k.K)) sums v
    let out1 := index_mut_back v2
    let (v3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out1 v
    let v4 ← seed_engine.k.K.encode k v3
    let out2 := index_mut_back1 v4
    ok (cont (iter1, out2))

/-- [nunatak_cores::coordinator::tags]: loop 2:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.tags_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.tags_loop1.body sums iter1 out1)
    (iter, out)

/-- [nunatak_cores::coordinator::tags]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.tags
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let t := Slice.len answers
  let sums ←
    alloc.vec.from_elem (BuiltinClone (seed_engine.fq.F × seed_engine.k.K))
      (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO) t
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) t
  let (sums1, good) ←
    coordinator.tags_loop0 { start := 0#usize, «end» := t } answers «at» t sums
      true
  let out1 ← coordinator.tags_loop1 { start := 0#usize, «end» := t } sums1 out
  if good
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [nunatak_cores::coordinator::heads]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.heads_loop.body
  (kind : Std.U8) (batch1 : Array Std.U8 64#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize out i
    let v1 ← coordinator.head v kind batch1 k
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [nunatak_cores::coordinator::heads]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.heads_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (kind : Std.U8) (batch1 : Array Std.U8 64#usize) (k : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.heads_loop.body kind batch1 k iter1 out1)
    (iter, out)

/-- [nunatak_cores::coordinator::heads]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.heads
  (out : Slice (alloc.vec.Vec Std.U8)) (kind : Std.U8)
  (batch1 : Array Std.U8 64#usize) (k : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len out
  coordinator.heads_loop { start := 0#usize, «end» := i } out kind batch1 k

/-- [nunatak_cores::coordinator::spend]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.spend
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec items.Name)
  (live : coordinator.Live) (stages : Std.Usize) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec items.Name) ×
    coordinator.Live)
  := do
  let s := alloc.vec.Vec.deref items1
  let i ← stages + 1#usize
  let i1 ← live.sent % i
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Name)
      live.of.names i1
  let o ← coordinator.find s n
  match o with
  | none => ok (items1, spent, live)
  | some «at» =>
    let (item, items2) ← alloc.vec.Vec.swap_remove Global items1 «at»
    let spent1 ← alloc.vec.Vec.push spent item.name
    ok (items2, spent1, { live with g := item.g })

/-- [nunatak_cores::coordinator::by_signer]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.by_signer_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8)) (t : Std.Usize)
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
    let i1 ← i % t
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out i1
    let i2 ← i / t
    let v1 ← Slice.index_usize answers i2
    let i3 ← i % t
    let i4 ← 32#usize * i3
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := i4 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := 32#usize }
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
    let out1 := index_mut_back v2
    ok (cont (iter1, out1))

/-- [nunatak_cores::coordinator::by_signer]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.by_signer_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (t : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.by_signer_loop.body answers t iter1 out1)
    (iter, out)

/-- [nunatak_cores::coordinator::by_signer]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.by_signer
  (answers : Slice (alloc.vec.Vec Std.U8)) (t : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) t
  let i := Slice.len answers
  let i1 ← t * i
  coordinator.by_signer_loop { start := 0#usize, «end» := i1 } answers t out

/-- [nunatak_cores::coordinator::approvals]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.approvals_loop.body
  (macs : Slice (alloc.vec.Vec Std.U8)) (batch1 : Array Std.U8 64#usize)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize out i
    let v1 ← coordinator.head v party.APPROVED batch1 k
    let out1 := index_mut_back v1
    let (v2, index_mut_back1) ← Slice.index_mut_usize out1 i
    let v3 ← Slice.index_usize macs i
    let s := alloc.vec.Vec.deref v3
    let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
    let s1 := index_mut_back1 v4
    ok (cont (iter1, s1))

/-- [nunatak_cores::coordinator::approvals]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.approvals_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (macs : Slice (alloc.vec.Vec Std.U8)) (batch1 : Array Std.U8 64#usize)
  (k : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.approvals_loop.body macs batch1 k iter1
      out1)
    (iter, out)

/-- [nunatak_cores::coordinator::approvals]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.approvals
  (out : Slice (alloc.vec.Vec Std.U8)) (macs : Slice (alloc.vec.Vec Std.U8))
  (batch1 : Array Std.U8 64#usize) (k : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len macs
  coordinator.approvals_loop { start := 0#usize, «end» := i } out macs batch1 k

/-- [nunatak_cores::coordinator::closes]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.closes_loop.body
  (closing : Slice ((Array Std.U8 64#usize) × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, _) ← Slice.index_usize closing i
    let (_, i1) ← Slice.index_usize closing i
    let out1 ← coordinator.heads out party.CLOSE a i1
    ok (cont (iter1, out1))

/-- [nunatak_cores::coordinator::closes]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.closes_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (closing : Slice ((Array Std.U8 64#usize) × Std.Usize)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.closes_loop.body closing iter1 out1)
    (iter, out)

/-- [nunatak_cores::coordinator::closes]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.closes
  (out : Slice (alloc.vec.Vec Std.U8))
  (closing : Slice ((Array Std.U8 64#usize) × Std.Usize)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len closing
  coordinator.closes_loop { start := 0#usize, «end» := i } out closing

/-- [nunatak_cores::coordinator::replies]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.replies_loop.body
  (live : coordinator.Live) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize out i
    let v1 ← coordinator.head v party.REPLY live.of.batch live.of.k
    let out1 := index_mut_back v1
    let (v2, index_mut_back1) ← Slice.index_mut_usize out1 i
    let s := alloc.vec.Vec.deref live.common
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
    let b ← alloc.vec.Vec.is_empty Global live.private
    let out2 ←
      if b
      then ok (index_mut_back1 v3)
      else
        do
        let out3 := index_mut_back1 v3
        let (v4, index_mut_back2) ← Slice.index_mut_usize out3 i
        let v5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) live.private i
        let s1 := alloc.vec.Vec.deref v5
        let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s1
        ok (index_mut_back2 v6)
    let (v4, index_mut_back2) ← Slice.index_mut_usize out2 i
    let v5 ← coordinator.head v4 party.NEXT live.of.batch live.of.k
    let s1 := index_mut_back2 v5
    ok (cont (iter1, s1))

/-- [nunatak_cores::coordinator::replies]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.replies_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (live : coordinator.Live) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.replies_loop.body live iter1 out1)
    (iter, out)

/-- [nunatak_cores::coordinator::replies]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.replies
  (out : Slice (alloc.vec.Vec Std.U8)) (live : coordinator.Live) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len out
  coordinator.replies_loop { start := 0#usize, «end» := i } out live

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::new]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.new
  (group : key.Group) (terms : seed_engine.keys.Terms)
  (setup : Array Std.U8 64#usize) (signers : Std.U32) (preparers : Std.U32)
  (approvers : Std.U32) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  let b ← profile.Profile.valid group.profile
  if b
  then
    let b1 ← profile.Profile.fits group.profile terms
    if b1
    then
      let b2 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
          terms.holders group.holders
      if b2
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let b3 ← profile.Profile.admits group.profile signers approvers
        if b3
        then
          let roles ← profile.Roles.new group.profile signers preparers
          let s := alloc.vec.Vec.deref group.pk
          let key1 ←
            mldsa.verify.PublicKey.with_matrix mldsa.params.Set.MlDsa65 s
              group.a group.tr
          match roles with
          | none => ok (core.result.Result.Err seed_engine.Abort.Order)
          | some roles1 =>
            match key1 with
            | none => ok (core.result.Result.Err seed_engine.Abort.Order)
            | some key2 =>
              let g ← key.Group.Insts.CoreCloneClone.clone group
              let l ← view.Limits.new group
              let c ← coordinator.Counts.Insts.CoreDefaultDefault.default
              ok (core.result.Result.Ok
                {
                  group := g,
                  key := key2,
                  terms,
                  setup,
                  limits := l,
                  roles := roles1,
                  items := (alloc.vec.Vec.new coordinator.Known),
                  spent := (alloc.vec.Vec.new items.Name),
                  dropped := (alloc.vec.Vec.new items.Name),
                  asked := (0#usize, 0#usize),
                  ended := none,
                  ready := (alloc.vec.Vec.new coordinator.Ready),
                  work := none,
                  mu := none,
                  current := none,
                  ahead := none,
                  ahead_due := false,
                  closing :=
                    (alloc.vec.Vec.new ((Array Std.U8 64#usize) × Std.Usize)),
                  approvers,
                  approved := none,
                  macs := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
                  look_ahead := true,
                  counts := c
                })
        else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::approvers]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.impl.approvers
  (self : coordinator.Coordinator) : Result Std.U32 := do
  ok self.approvers

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::ask]: loop body 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.coordinator.Coordinator.ask_loop.body
  (i : Std.U32) (dropped : alloc.vec.Vec Std.U8)
  (preparers : alloc.vec.Vec Std.Usize) (both : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        preparers i1
    let i3 ← i >>> i2
    let i4 ← lift (i3 &&& 1#u32)
    if i4 = 1#u32
    then
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 dropped
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, out1))
    else
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 both
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, out1))

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::ask]: loop 0:
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_cores.coordinator.Coordinator.ask_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (dropped : alloc.vec.Vec Std.U8) (preparers : alloc.vec.Vec Std.Usize)
  (both : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.ask_loop.body i dropped
      preparers both iter1 out1)
    (iter, out)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::ask]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.ask
  (self : coordinator.Coordinator) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let s := alloc.vec.Vec.deref self.dropped
  let i ← party.MOST_DROPPED / 2#usize
  let dropped ← coordinator.listed s i
  let preparers ← seed_engine.program.members self.roles.preparers
  let s1 := alloc.vec.Vec.deref self.spent
  let i1 ← party.MOST_DROPPED / 2#usize
  let both ← coordinator.listed s1 i1
  let i2 := alloc.vec.Vec.len both
  let i3 ← i2 / 10#usize
  let i4 := alloc.vec.Vec.len dropped
  let i5 ← i4 / 10#usize
  let s2 := alloc.vec.Vec.deref dropped
  let both1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 both s2
  let i6 := alloc.vec.Vec.len preparers
  let out ←
    coordinator.Coordinator.ask_loop { start := 0#usize, «end» := i6 }
      self.roles.signers dropped preparers both1 (alloc.vec.Vec.new
      (alloc.vec.Vec Std.U8))
  ok (out, { self with asked := (i3, i5), ended := none })

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::close]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.close
  (self : coordinator.Coordinator) (live : coordinator.Live) :
  Result coordinator.Coordinator
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.items)
  let s1 ← coordinator.free s live.of.batch live.of.k
  let v ← alloc.vec.Vec.push self.closing (live.of.batch, live.of.k)
  let v1 := deref_mut_back s1
  ok { self with items := v1, closing := v }

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::give_up]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.give_up
  (self : coordinator.Coordinator) (live : coordinator.Live) :
  Result coordinator.Coordinator
  := do
  let s := alloc.vec.Vec.deref self.items
  let s1 := alloc.vec.Vec.deref live.of.names
  let v ← coordinator.list_unknown s s1 self.dropped
  coordinator.Coordinator.close { self with dropped := v } live

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::close_flights]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.close_flights
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (o, o1) := core.option.Option.take self.current
  let self1 ←
    match o with
    | none => ok { self with current := o1 }
    | some live =>
      coordinator.Coordinator.give_up { self with current := o1 } live
  let (o2, o3) := core.option.Option.take self1.ahead
  match o2 with
  | none => ok { self1 with ahead := o3 }
  | some live => coordinator.Coordinator.close { self1 with ahead := o3 } live

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::order]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.order
  (self : coordinator.Coordinator) (attempts : Std.Usize)
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (items.Order × seed_engine.name.Request)
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  let b := core.option.Option.is_some self.work
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    if attempts = 0#usize
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      if attempts > profile.MOST_ATTEMPTS
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let i := alloc.vec.Vec.len self.roles.order
        let b1 ← coordinator.sized salts i 64#usize
        if b1
        then
          let (i1, i2) := self.asked
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              items.Name) self.spent { start := i1 }
          let v ← alloc.slice.Slice.to_vec items.Name.Insts.CoreCloneClone s
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              items.Name) self.dropped { start := i2 }
          let v1 ← alloc.slice.Slice.to_vec items.Name.Insts.CoreCloneClone s1
          let b2 := core.option.Option.is_none self.mu
          let self1 ←
            if b2
            then
              coordinator.Coordinator.close_flights
                {
                  self
                    with
                    spent := v, dropped := v1, asked := (0#usize, 0#usize)
                }
            else
              ok
                {
                  self
                    with
                    spent := v, dropped := v1, asked := (0#usize, 0#usize)
                }
          let i3 := alloc.vec.Vec.len self1.spent
          let i4 := alloc.vec.Vec.len self1.dropped
          let i5 ← 2#usize * i4
          let i6 ← i3 + i5
          let i7 := alloc.vec.Vec.len self1.closing
          let listed ← i6 + i7
          let b3 := core.option.Option.is_some self1.current
          let i8 ← lift (UScalar.cast_fromBool .Usize b3)
          let i9 ← 2#usize * i8
          let b4 := core.option.Option.is_some self1.ahead
          let i10 ← lift (UScalar.cast_fromBool .Usize b4)
          let flights ← i9 + i10
          let i11 := alloc.vec.Vec.len self1.items
          let i12 := alloc.vec.Vec.len self1.ready
          let i13 ← i11 + i12
          let i14 ← i13 + listed
          let held ← i14 + flights
          let b5 ← party.has_room held attempts self1.group.profile.stages
          if b5
          then
            let (s2, deref_mut_back) ←
              lift (alloc.vec.Vec.deref_mut self1.items)
            let i15 ← 1#usize + self1.group.profile.stages
            let (attempts1, s3) ← coordinator.carried s2 attempts i15
            let salts1 ← coordinator.digests salts
            let v2 ←
              items.Order.encode
                {
                  signers := self1.roles.signers,
                  approvers := self1.approvers,
                  attempts := attempts1
                }
            let v3 := deref_mut_back s3
            ok (core.result.Result.Ok
              ({
                 signers := self1.roles.signers,
                 approvers := self1.approvers,
                 attempts := attempts1
               },
              {
                kid := self1.group.kid,
                setup := self1.setup,
                preparers := self1.roles.preparers,
                outsiders := 0#u32,
                body := v2,
                salts := salts1
              }), { self1 with items := v3 })
          else
            let b6 ← alloc.vec.Vec.is_empty Global self1.ready
            if b6
            then
              if flights = 0#usize
              then
                let b7 ← alloc.vec.Vec.is_empty Global self1.dropped
                if b7
                then
                  let i15 ← 2#usize + self1.group.profile.stages
                  let i16 ← attempts * i15
                  let (some1, v2) ← coordinator.last self1.items i16
                  let (_, v3) ← coordinator.forget some1 self1.dropped
                  ok (core.result.Result.Err seed_engine.Abort.Order,
                    { self1 with items := v2, dropped := v3 })
                else ok (core.result.Result.Err seed_engine.Abort.Order, self1)
              else ok (core.result.Result.Err seed_engine.Abort.Order, self1)
            else ok (core.result.Result.Err seed_engine.Abort.Order, self1)
        else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::unapprove]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.unapprove
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let v ← alloc.vec.Vec.clear Global self.macs
  ok { self with approved := none, macs := v }

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::close_of]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.close_of
  (self : coordinator.Coordinator) (live : Option coordinator.Live)
  (batch1 : Array Std.U8 64#usize) :
  Result ((Option coordinator.Live) × coordinator.Coordinator)
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch live
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 val.of.batch
        batch1
    if b
    then let self1 ← coordinator.Coordinator.close self val
         ok (none, self1)
    else ok (some val, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        coordinator.Live residual
    ok (o, self)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::take_back]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.take_back
  (self : coordinator.Coordinator) (batch1 : Array Std.U8 64#usize)
  (names : Slice items.Name) :
  Result coordinator.Coordinator
  := do
  let (kept, v) ← coordinator.others self.ready batch1
  let (_, v1) ← coordinator.pour kept v
  let (ahead, o) := core.option.Option.take self.ahead
  let (o1, self1) ←
    coordinator.Coordinator.close_of { self with ready := v1, ahead := o }
      ahead batch1
  let (current, o2) := core.option.Option.take self1.current
  let (o3, self2) ←
    coordinator.Coordinator.close_of { self1 with current := o2, ahead := o1 }
      current batch1
  let s := alloc.vec.Vec.deref self2.items
  let v2 ← coordinator.list_unknown s names self2.dropped
  let (v3, v4) ← coordinator.remove_all self2.items names v2
  ok { self2 with items := v3, dropped := v4, current := o3 }

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::fail]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.fail
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let self1 ← coordinator.Coordinator.unapprove { self with work := none }
  let (o, o1) := core.option.Option.take self1.ended
  let self2 ←
    match o with
    | none => ok { self1 with ended := o1 }
    | some p =>
      let (batch1, names) := p
      let s := alloc.vec.Vec.deref names
      coordinator.Coordinator.take_back { self1 with ended := o1 } batch1 s
  let (v, v1) ← coordinator.remove_locked self2.items self2.dropped
  ok { self2 with items := v, dropped := v1 }

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::request]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.request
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
    let s := alloc.vec.Vec.deref self1.items
    let (rids, g) ← coordinator.held s order
    let s1 := alloc.vec.Vec.deref rids
    let s2 := alloc.vec.Vec.deref g
    let r1 ← batch.Watch.new self1.group self1.terms request order s1 s2
    match r1 with
    | core.result.Result.Ok watch =>
      let a ← batch.Watch.impl.rid watch
      let v ← seed_engine.name.Request.encode request
      ok (core.result.Result.Ok v,
        { self1 with work := (some { watch := (some watch), order, rid := a })
        })
    | core.result.Result.Err why =>
      let self2 ← coordinator.Coordinator.fail self1
      ok (core.result.Result.Err why, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self1)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::pass]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.pass
  (self : coordinator.Coordinator) (seen : items.Seen) :
  Result coordinator.Coordinator
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none => ok { self with work := o1 }
  | some work =>
    let ((all, new), v, v1, seen1) ←
      coordinator.hold_all self.items self.spent work seen
    let i := alloc.vec.Vec.len work.order.attempts
    let i1 := alloc.vec.Vec.len new
    let i2 ← i - i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← self.counts.void + i3
    let (old, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault coordinator.Ready)
        self.ready
    let (_, v3) ← coordinator.pour new v2
    let (v4, _) ← alloc.vec.Vec.append Global v3 old
    ok
      {
        self
          with
          items := v,
          spent := v1,
          ended := (some (seen1.digest, all)),
          ready := v4,
          work := o1,
          counts := { self.counts with void := i4 }
      }

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::knows]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.knows
  (self : coordinator.Coordinator) (batch1 : Array Std.U8 64#usize) :
  Result Bool
  := do
  let b ← coordinator.flies_in self.current batch1
  let b1 ← coordinator.flies_in self.ahead batch1
  let s := alloc.vec.Vec.deref self.items
  let b2 ← coordinator.made_in s batch1
  let s1 := alloc.vec.Vec.deref self.ready
  let b3 ← coordinator.ready_in s1 batch1
  ok ((b2 || b3) || (b || b1))

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::batch]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.batch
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
        let o ← batch.Watch.seen watch1 self.group
        match o with
        | none =>
          ok (core.result.Result.Ok (replies, false),
            { self with work := (some { w with watch := (some watch1) }) })
        | some seen =>
          let b ←
            coordinator.Coordinator.knows
              { self with work := (some { w with watch := (some watch1) }) }
              seen.digest
          if b
          then
            let self1 ←
              coordinator.Coordinator.fail
                { self with work := (some { w with watch := (some watch1) }) }
            ok (core.result.Result.Err seed_engine.Abort.Used, self1)
          else
            let self1 ←
              coordinator.Coordinator.pass
                { self with work := (some { w with watch := (some watch1) }) }
                seen
            ok (core.result.Result.Ok (replies, true), self1)
      | core.result.Result.Err why =>
        let self1 ←
          coordinator.Coordinator.fail
            { self with work := (some { w with watch := (some watch1) }) }
        ok (core.result.Result.Err why, self1)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::discard]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.discard
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (v, v1) ← coordinator.forget self.items self.spent
  let v2 ← alloc.vec.Vec.clear Global self.ready
  let v3 ← alloc.vec.Vec.clear Global self.closing
  coordinator.Coordinator.unapprove
    {
      self
        with
        items := v,
        spent := v1,
        ended := none,
        ready := v2,
        work := none,
        mu := none,
        current := none,
        ahead := none,
        closing := v3
    }

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::unapproved]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.unapproved
  (self : coordinator.Coordinator) :
  Result (Option (Array Std.U8 64#usize))
  := do
  if self.approvers = 0#u32
  then ok none
  else
    let b ← alloc.vec.Vec.is_empty Global self.ready
    if b
    then ok none
    else
      let i := alloc.vec.Vec.len self.ready
      let i1 ← i - 1#usize
      let r ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Ready) self.ready i1
      let b1 ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
          self.approved (some r.batch)
      if b1
      then ok none
      else ok (some r.batch)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::start]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.start
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Option coordinator.Live) × coordinator.Coordinator × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let o ← coordinator.Coordinator.unapproved self
  let b := core.option.Option.is_some o
  if b
  then ok (none, self, out)
  else
    let (o1, v) ← alloc.vec.Vec.pop Global self.ready
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (macs, v1) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec
          Std.U8)) self.macs
      let s := alloc.vec.Vec.deref macs
      let out1 ← coordinator.approvals out s val.batch val.k
      let out2 ← coordinator.heads out1 party.START val.batch val.k
      let i ← self.counts.started + 1#u64
      let s1 := alloc.vec.Vec.deref val.difference
      let view1 ← view.View.new self.limits s1 mu
      ok (some
        {
          of := val,
          view := view1,
          sent := 0#usize,
          common := (alloc.vec.Vec.new Std.U8),
          «private» := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
          g := (alloc.vec.Vec.new Std.U8)
        },
        {
          self
            with
            ready := v, macs := v1, counts := { self.counts with started := i }
        }, out2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          coordinator.Live residual
      ok (o2, { self with ready := v }, out)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::look]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.look
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Coordinator × (Slice (alloc.vec.Vec Std.U8)))
  := do
  if self.look_ahead
  then
    let b := core.option.Option.is_none self.ahead
    if b
    then
      let (o, self1, out1) ← coordinator.Coordinator.start self mu out
      let b1 := core.option.Option.is_some o
      ok ({ self1 with ahead := o, ahead_due := b1 }, out1)
    else ok (self, out)
  else ok (self, out)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::closed]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.closed
  (self : coordinator.Coordinator) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let i ← profile.Profile.t self.group.profile
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) i
  let i1 ← coordinator.MOST_CLOSED
  let (told, v) ← coordinator.last self.closing i1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 := alloc.vec.Vec.deref told
  let s2 ← coordinator.closes s s1
  let (_, v1) ← coordinator.pour told v
  let out1 := deref_mut_back s2
  ok (out1, { self with ahead_due := false, closing := v1 })

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::advance]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.advance
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize)
  (live : coordinator.Live) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let (out, self1) ← coordinator.Coordinator.closed self
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 ← coordinator.replies s live
  let i ← live.sent + 1#usize
  let i1 ← lift (UScalar.cast_fromBool .U64 (i = 1#usize))
  let i2 ← self1.counts.tried + i1
  let i3 ← self.group.profile.stages + 1#usize
  if i <= i3
  then
    let (v, v1, live1) ←
      coordinator.spend self1.items self1.spent
        { live with sent := i, common := (alloc.vec.Vec.new Std.U8) }
        self.group.profile.stages
    let out1 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out1)
    let (self2, s3) ←
      coordinator.Coordinator.look
        {
          self1
            with
            items := v,
            spent := v1,
            counts := { self1.counts with tried := i2 }
        } mu s2
    let out2 := deref_mut_back1 s3
    ok (out2, { self2 with current := (some live1) })
  else
    let out1 := deref_mut_back s1
    ok (out1,
      {
        self1
          with
          current :=
            (some
              { live with sent := i, common := (alloc.vec.Vec.new Std.U8) }),
          counts := { self1.counts with tried := i2 }
      })

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::open]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.open
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.ready
  if b
  then ok (coordinator.Turn.Empty, self)
  else
    let o ← coordinator.Coordinator.unapproved self
    match o with
    | none =>
      let (out, self1) ← coordinator.Coordinator.closed self
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let (o1, self2, s1) ← coordinator.Coordinator.start self1 mu s
      let out1 := deref_mut_back s1
      ok (coordinator.Turn.Send out1, { self2 with current := o1 })
    | some batch1 =>
      let s ← lift (Array.to_slice batch1)
      let asked ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let a ← lift (core.num.U32.to_le_bytes self.roles.signers)
      let s1 ← lift (Array.to_slice a)
      let asked1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 asked s1
      ok (coordinator.Turn.Ask asked1, self)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::go_on]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.go_on
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  match self.mu with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some mu =>
    let (o, o1) := core.option.Option.take self.current
    match o with
    | none =>
      let (o2, o3) := core.option.Option.take self.ahead
      match o2 with
      | none =>
        let (t, self1) ←
          coordinator.Coordinator.open { self with current := o1, ahead := o3 }
            mu
        ok (core.result.Result.Ok t, self1)
      | some live =>
        let (v, self1) ←
          coordinator.Coordinator.advance
            { self with current := o1, ahead := o3 } mu live
        ok (core.result.Result.Ok (coordinator.Turn.Send v), self1)
    | some live =>
      let (v, self1) ←
        coordinator.Coordinator.advance { self with current := o1 } mu live
      ok (core.result.Result.Ok (coordinator.Turn.Send v), self1)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::begin]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.begin
  (self : coordinator.Coordinator) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let o ← mldsa.hash.mu self.group.tr ctx message
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  | some _ =>
    let self1 ← coordinator.Coordinator.close_flights self
    let self2 ← coordinator.Coordinator.unapprove { self1 with mu := o }
    coordinator.Coordinator.go_on self2

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::resume]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.resume
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let b ← coordinator.waits self.current
  let self1 ←
    if b
    then
      do
      let self2 ← coordinator.Coordinator.close_flights self
      coordinator.Coordinator.unapprove self2
    else ok self
  coordinator.Coordinator.go_on self1

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::approved]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.impl.approved
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let t ← profile.Profile.t self.group.profile
  let i ← core.num.U32.count_ones self.approvers
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← 32#usize * t
  let b ← coordinator.sized answers i1 i2
  if b
  then
    let o ← coordinator.Coordinator.unapproved self
    let v ← coordinator.by_signer answers t
    coordinator.Coordinator.resume { self with approved := o, macs := v }
  else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::add]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.add
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result ((core.result.Result Bool seed_engine.Abort) × coordinator.Live)
  := do
  let len ← view.Limits.reply_bytes self.limits live.sent
  if live.sent = 0#usize
  then
    let v ← coordinator.xor answers «at» len
    if live.sent > self.group.profile.stages
    then
      let i ← «at» + len
      let r ← coordinator.tags answers i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref v
        let (r1, v1) ← view.View.take live.view self.limits live.sent s
        ok (r1, { live with view := v1, common := v, «private» := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, { live with common := v })
    else
      let s := alloc.vec.Vec.deref v
      let (r, v1) ← view.View.take live.view self.limits live.sent s
      ok (r, { live with view := v1, common := v })
  else
    let i ← len * 8#usize
    let i1 ← i / 23#usize
    let r ← coordinator.sum answers «at» i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let v ← seed_engine.wire.put_values (alloc.vec.Vec.new Std.U8) s 23#usize
      if live.sent > self.group.profile.stages
      then
        let i2 ← «at» + len
        let r1 ← coordinator.tags answers i2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s1 := alloc.vec.Vec.deref v
          let (r2, v1) ← view.View.take live.view self.limits live.sent s1
          ok (r2, { live with view := v1, common := v, «private» := val1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Bool (core.convert.FromSame seed_engine.Abort) residual
          ok (r2, { live with common := v })
      else
        let s1 := alloc.vec.Vec.deref v
        let (r1, v1) ← view.View.take live.view self.limits live.sent s1
        ok (r1, { live with view := v1, common := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, live)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::finish]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.finish
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (mu : Array Std.U8 64#usize) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) seed_engine.Abort)
  := do
  let o ← profile.Profile.release_bits self.group.profile
  let r ← coordinator.released answers o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref live.g
    let s1 := alloc.vec.Vec.deref val
    let o1 ← view.View.response live.view self.limits s s1
    match o1 with
    | none => ok (core.result.Result.Err seed_engine.Abort.Test)
    | some z =>
      let i ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
      let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
      let s2 ← lift (Array.to_slice live.view.c_tilde)
      let s3 ← lift (Array.to_slice z)
      let s4 ← lift (Array.to_slice live.view.w1)
      let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
      let (made, s6) ←
        mldsa.verify.PublicKey.assemble_for self.key live.view.c s2 s3 s4 s5
      if made
      then
        let sig1 := deref_mut_back s6
        let s7 := alloc.vec.Vec.deref sig1
        let b ← mldsa.verify.PublicKey.verify_mu self.key mu s7
        if b
        then ok (core.result.Result.Ok (some sig1))
        else ok (core.result.Result.Ok none)
      else ok (core.result.Result.Ok none)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame seed_engine.Abort)
      residual

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::take_ahead]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.take_ahead
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) :
  Result coordinator.Coordinator
  := do
  if self.ahead_due
  then
    let (o, o1) := core.option.Option.take self.ahead
    match o with
    | none => ok { self with ahead := o1 }
    | some ahead =>
      let (r, ahead1) ←
        coordinator.Coordinator.add { self with ahead := o1 } ahead answers
          «at»
      match r with
      | core.result.Result.Ok b =>
        if b
        then ok { self with ahead := (some ahead1) }
        else coordinator.Coordinator.close { self with ahead := o1 } ahead1
      | core.result.Result.Err _ =>
        coordinator.Coordinator.close { self with ahead := o1 } ahead1
  else ok self

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::take]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.take
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (mu : Array Std.U8 64#usize) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Bool × (Option (alloc.vec.Vec Std.U8)))
    seed_engine.Abort) × coordinator.Coordinator × coordinator.Live)
  := do
  let first ← view.Limits.sent_bytes self.limits live.sent
  let i ← lift (UScalar.cast_fromBool .Usize self.ahead_due)
  let i1 ← view.Limits.sent_bytes self.limits 0#usize
  let i2 ← i * i1
  let len ← first + i2
  let i3 ← profile.Profile.t self.group.profile
  let b ← coordinator.sized answers i3 len
  if b
  then
    let i4 ← self.group.profile.stages + 1#usize
    if live.sent > i4
    then
      let i5 ← self.counts.released + 1#u64
      let r ←
        coordinator.Coordinator.finish
          { self with counts := { self.counts with released := i5 } } live mu
          answers
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (false, val),
          { self with counts := { self.counts with released := i5 } }, live)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Bool × (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r1, { self with counts := { self.counts with released := i5 } },
          live)
    else
      let b1 : Bool ←
        if 0#usize < live.sent
        then ok (live.sent <= self.group.profile.stages)
        else ok false
      let i5 ← lift (UScalar.cast_fromBool .U64 b1)
      let i6 ← self.counts.blocks + i5
      let i7 ←
        lift (UScalar.cast_fromBool .U64 (live.sent >
          self.group.profile.stages))
      let i8 ← self.counts.nonces + i7
      let (r, live1) ←
        coordinator.Coordinator.add
          { self with counts := { self.counts with blocks := i6, nonces := i8 }
          } live answers 0#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let self1 ←
          coordinator.Coordinator.take_ahead
            {
              self
                with
                counts := { self.counts with blocks := i6, nonces := i8 }
            } answers first
        ok (core.result.Result.Ok (val, none), self1, live1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Bool × (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r1,
          { self with counts := { self.counts with blocks := i6, nonces := i8 }
          }, live1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed, self, live)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::refuse]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.refuse
  (self : coordinator.Coordinator) (live : coordinator.Live) :
  Result coordinator.Coordinator
  := do
  let self1 ← coordinator.Coordinator.give_up self live
  let self2 ←
    if self1.ahead_due
    then
      let (o, o1) := core.option.Option.take self1.ahead
      match o with
      | none => ok { self1 with ahead := o1 }
      | some ahead =>
        coordinator.Coordinator.close { self1 with ahead := o1 } ahead
    else ok self1
  coordinator.Coordinator.unapprove self2

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::answered]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.answered
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.current
  match self.mu with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with current := o1 })
  | some mu =>
    match o with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with current := o1 })
    | some live =>
      let (r, self1, live1) ←
        coordinator.Coordinator.take { self with current := o1 } live mu
          answers
      match r with
      | core.result.Result.Ok p =>
        let (b, o2) := p
        if b
        then
          coordinator.Coordinator.go_on { self1 with current := (some live1) }
        else
          match o2 with
          | none =>
            let i ← self1.group.profile.stages + 1#usize
            let self2 ←
              if live1.sent <= i
              then coordinator.Coordinator.close self1 live1
              else ok self1
            coordinator.Coordinator.go_on self2
          | some sig =>
            ok (core.result.Result.Ok (coordinator.Turn.Signed sig),
              { self1 with mu := none })
      | core.result.Result.Err why =>
        let self2 ← coordinator.Coordinator.refuse self1 live1
        ok (core.result.Result.Err why, self2)

/-- [nunatak_cores::coordinator::{nunatak_cores::coordinator::Coordinator}::round]:
    Source: 'nunatak-cores/src/coordinator.rs' -/
def _root_.nunatak_cores.coordinator.Coordinator.round
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let i ← coordinator.MOST_CLOSED
  let (told, v) ← coordinator.last self.closing i
  let kept := alloc.vec.Vec.len v
  let (out, self1) ←
    coordinator.Coordinator.answered { self with closing := v } answers
  let b ← core.result.Result.is_err out
  if b
  then
    let (new, v1) ← coordinator.above self1.closing kept
    let (_, v2) ← coordinator.pour told v1
    let (_, v3) ← coordinator.pour new v2
    ok (out, { self1 with closing := v3 })
  else ok (out, self1)

end nunatak_cores
