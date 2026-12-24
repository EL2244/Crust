-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.CoreSrcBorrow
import Rust.ChainLocked.Funs.CoreSrcOpsRange
import Rust.ChainLocked.Funs.CoreSrcTime
import Rust.ChainLocked.Funs.Maps
import Rust.Std.Extra.MapEnds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::notes::{impl core::clone::Clone for chain_locked::notes::Known}::clone]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Known.Insts.CoreCloneClone.clone
  (self : notes.Known) : Result notes.Known := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.message
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.head
  let o ← freshet.notarization.Opened.Insts.CoreCloneClone.clone self.opened
  ok { message := v, head := v1, opened := o }

/-- Trait implementation: [chain_locked::notes::{impl core::clone::Clone for chain_locked::notes::Known}]
    Source: 'locked/src/notes.rs' -/
@[reducible]
def _root_.chain_locked.notes.Known.Insts.CoreCloneClone : core.clone.Clone notes.Known := {
  clone := notes.Known.Insts.CoreCloneClone.clone
}

/-- [chain_locked::notes::{impl core::clone::Clone for chain_locked::notes::Ended}::clone]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Ended.Insts.CoreCloneClone.clone
  (self : notes.Ended) : Result notes.Ended := do
  ok self

/-- Trait implementation: [chain_locked::notes::{impl core::clone::Clone for chain_locked::notes::Ended}]
    Source: 'locked/src/notes.rs' -/
@[reducible]
def _root_.chain_locked.notes.Ended.Insts.CoreCloneClone : core.clone.Clone notes.Ended := {
  clone := notes.Ended.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_locked::notes::{impl core::marker::Copy for chain_locked::notes::Ended}]
    Source: 'locked/src/notes.rs' -/
@[reducible]
def _root_.chain_locked.notes.Ended.Insts.CoreMarkerCopy : core.marker.Copy notes.Ended := {
  cloneInst := notes.Ended.Insts.CoreCloneClone
}

/-- [chain_locked::notes::{chain_locked::notes::Ended}::aged]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Ended.aged
  (self : notes.Ended) (held1 : Std.U64) (view : Std.U64)
  (now : core.time.Duration) (patience : core.time.Duration) :
  Result Bool
  := do
  let i ← held1 + 2#u64
  if i > view
  then ok false
  else
    let «end» ←
      core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign 
        self.at patience
    core.cmp.PartialOrd.le.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration «end» now

/-- [chain_locked::notes::{chain_locked::notes::Notes}::new]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.new : Result notes.Notes := do
  let bm ← alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U64 notes.Known
  let bm1 ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U64 notes.Ended
  ok { opened := bm, ended := bm1 }

/-- [chain_locked::notes::{chain_locked::notes::Notes}::opened]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.impl.opened
  (self : notes.Notes) (view : Std.U64) : Result (Option notes.Known) := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
      self.opened view
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let k ← notes.Known.Insts.CoreCloneClone.clone val
    ok (some k)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      notes.Known residual

/-- [chain_locked::notes::{chain_locked::notes::Notes}::opened_on]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.opened_on
  (self : notes.Notes) (view : Std.U64) (message : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Std.U8) × freshet.notarization.Opened))
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
      self.opened view
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        val.message ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s message
    if b
    then
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 val.head
      let o1 ←
        freshet.notarization.Opened.Insts.CoreCloneClone.clone val.opened
      ok (some (v, o1))
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × freshet.notarization.Opened) residual

/-- [chain_locked::notes::{chain_locked::notes::Notes}::open]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.open
  (self : notes.Notes) (view : Std.U64) (known : notes.Known) :
  Result notes.Notes
  := do
  let (e, entry_back) ←
    alloc.collections.btree.map.BTreeMap.entry core.core.clone.CloneGlobal
      core.cmp.OrdU64 self.opened view
  let (k, or_insert_back) ←
    alloc.collections.btree.map.entry.Entry.or_insert core.cmp.OrdU64
      core.core.clone.CloneGlobal e known
  let e1 := or_insert_back k
  let bm := entry_back e1
  ok { self with opened := bm }

/-- [chain_locked::notes::{chain_locked::notes::Notes}::entry]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.entry
  (self : notes.Notes) (view : Std.U64) (now : core.time.Duration) :
  Result notes.Ended
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
      self.ended view
  match o with
  | none => ok { «at» := now, skipped := false, done := false }
  | some ended => ok ended

/-- [chain_locked::notes::{chain_locked::notes::Notes}::settle]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.settle
  (self : notes.Notes) (view : Std.U64) (now : core.time.Duration) :
  Result notes.Notes
  := do
  let entry ← notes.Notes.entry self view now
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      core.cmp.OrdU64 self.ended view { entry with done := true }
  let bm1 ← maps.keep self.opened view none
  ok { opened := bm1, ended := bm }

/-- [chain_locked::notes::{chain_locked::notes::Notes}::lowest_end]: loop body 0:
    Source: 'locked/src/notes.rs' -/
@[rust_loop_body]
def _root_.chain_locked.notes.Notes.lowest_end_loop.body
  (view : Std.U64) (now : core.time.Duration) (patience : core.time.Duration)
  (iter : alloc.collections.btree.map.Iter Std.U64 notes.Ended)
  (newest : Std.U64) (waiting : Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Std.U64 notes.Ended) ×
    Std.U64 × Std.U64) (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done (newest, waiting))
  | some p =>
    let (held1, ended) := p
    let b ← notes.Ended.aged ended held1 view now patience
    if b
    then ok (cont (iter1, held1, waiting))
    else
      if held1 < waiting
      then ok (cont (iter1, newest, held1))
      else ok (cont (iter1, newest, waiting))

/-- [chain_locked::notes::{chain_locked::notes::Notes}::lowest_end]: loop 0:
    Source: 'locked/src/notes.rs' -/
@[rust_loop]
def _root_.chain_locked.notes.Notes.lowest_end_loop
  (iter : alloc.collections.btree.map.Iter Std.U64 notes.Ended)
  (view : Std.U64) (now : core.time.Duration) (patience : core.time.Duration)
  (newest : Std.U64) (waiting : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, newest1, waiting1) => notes.Notes.lowest_end_loop.body view
      now patience iter1 newest1 waiting1)
    (iter, newest, waiting)

/-- [chain_locked::notes::{chain_locked::notes::Notes}::lowest_end]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.lowest_end
  (self : notes.Notes) (view : Std.U64) (now : core.time.Duration)
  (patience : core.time.Duration) :
  Result Std.U64
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.ended
  let (newest, waiting) ←
    notes.Notes.lowest_end_loop iter view now patience 0#u64 core.num.U64.MAX
  core.cmp.Ord.min.trait_default core.cmp.OrdU64 newest waiting

/-- [chain_locked::notes::{chain_locked::notes::Notes}::failed]: loop body 0:
    Source: 'locked/src/notes.rs' -/
@[rust_loop_body]
def _root_.chain_locked.notes.Notes.failed_loop.body
  (view : Std.U64) (now : core.time.Duration) (patience : core.time.Duration)
  (iter : alloc.collections.btree.map.Range Std.U64 notes.Ended)
  («open» : Std.Usize) (skipped : Std.Usize) :
  Result (ControlFlow ((alloc.collections.btree.map.Range Std.U64 notes.Ended)
    × Std.Usize × Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done («open», skipped))
  | some p =>
    let (held1, ended) := p
    if held1 >= 3#u64
    then
      if ended.done
      then ok (cont (iter1, «open», skipped))
      else
        let b ← notes.Ended.aged ended held1 view now patience
        if b
        then
          let open1 ← «open» + 1#usize
          let i ← lift (core.convert.num.FromUsizeBool.from ended.skipped)
          let skipped1 ← skipped + i
          ok (cont (iter1, open1, skipped1))
        else ok (cont (iter1, «open», skipped))
    else ok (cont (iter1, «open», skipped))

/-- [chain_locked::notes::{chain_locked::notes::Notes}::failed]: loop 0:
    Source: 'locked/src/notes.rs' -/
@[rust_loop]
def _root_.chain_locked.notes.Notes.failed_loop
  (iter : alloc.collections.btree.map.Range Std.U64 notes.Ended)
  (view : Std.U64) (now : core.time.Duration) (patience : core.time.Duration)
  («open» : Std.Usize) (skipped : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, open1, skipped1) => notes.Notes.failed_loop.body view now
      patience iter1 open1 skipped1)
    (iter, «open», skipped)

/-- [chain_locked::notes::{chain_locked::notes::Notes}::failed]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.failed
  (self : notes.Notes) (least : Std.U64) («end» : Std.U64) (view : Std.U64)
  (now : core.time.Duration) (patience : core.time.Duration) :
  Result (Std.Usize × Std.Usize)
  := do
  let i ← «end» + 1#u64
  let iter ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.U64) self.ended
      { start := least, «end» := i }
  notes.Notes.failed_loop iter view now patience 0#usize 0#usize

/-- [chain_locked::notes::too_many]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.too_many
  (f : Std.Usize) (skipped : Std.Usize) («open» : Std.Usize) :
  Result Bool
  := do
  if skipped > f
  then ok true
  else
    let i ← f + 1#usize
    let i1 ← core.num.Usize.div_ceil f 2#usize
    let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i1 4#usize
    let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i2
    let i4 ← f + i3
    ok («open» >= i4)

/-- [chain_locked::notes::{chain_locked::notes::Notes}::stalled]: loop body 0:
    Source: 'locked/src/notes.rs' -/
@[rust_loop_body]
def _root_.chain_locked.notes.Notes.stalled_loop.body
  (bm : alloc.collections.btree.map.BTreeMap Std.U64 notes.Known Global)
  (bm1 : alloc.collections.btree.map.BTreeMap Std.U64 notes.Ended Global)
  (n : Std.Usize) (f : Std.Usize) (view : Std.U64) (now : core.time.Duration)
  (patience : core.time.Duration)
  (iter : alloc.collections.btree.map.Iter Std.U64 notes.Ended) (found : Bool)
  :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Std.U64 notes.Ended) ×
    Bool) Bool)
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done found)
  | some p =>
    let («end», ended) := p
    let b ← notes.Ended.aged ended «end» view now patience
    if b
    then
      let i ← lift (UScalar.cast .U64 n)
      let i1 ← i - 1#u64
      let i2 ← lift (core.num.U64.saturating_sub «end» i1)
      let («open», skipped) ←
        notes.Notes.failed { opened := bm, ended := bm1 } i2 «end» view now
          patience
      if found
      then ok (cont (iter1, true))
      else
        let found1 ← notes.too_many f skipped «open»
        ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [chain_locked::notes::{chain_locked::notes::Notes}::stalled]: loop 0:
    Source: 'locked/src/notes.rs' -/
@[rust_loop]
def _root_.chain_locked.notes.Notes.stalled_loop
  (iter : alloc.collections.btree.map.Iter Std.U64 notes.Ended)
  (bm : alloc.collections.btree.map.BTreeMap Std.U64 notes.Known Global)
  (bm1 : alloc.collections.btree.map.BTreeMap Std.U64 notes.Ended Global)
  (n : Std.Usize) (f : Std.Usize) (view : Std.U64) (now : core.time.Duration)
  (patience : core.time.Duration) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => notes.Notes.stalled_loop.body bm bm1 n f view now
      patience iter1 found1)
    (iter, found)

/-- [chain_locked::notes::{chain_locked::notes::Notes}::stalled]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.stalled
  (self : notes.Notes) (n : Std.Usize) (f : Std.Usize) (view : Std.U64)
  (now : core.time.Duration) (patience : core.time.Duration) :
  Result Bool
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.ended
  notes.Notes.stalled_loop iter self.opened self.ended n f view now patience
    false

/-- [chain_locked::notes::{chain_locked::notes::Notes}::votes_in]:
    Source: 'locked/src/notes.rs' -/
def _root_.chain_locked.notes.Notes.votes_in
  (self : notes.Notes) (n : Std.Usize) (f : Std.Usize) (view : Std.U64)
  (skips : Bool) (now : core.time.Duration) (patience : core.time.Duration) :
  Result (Bool × notes.Notes)
  := do
  let entry ← notes.Notes.entry self view now
  if entry.skipped
  then
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 self.ended view entry
    let stalled ←
      notes.Notes.stalled { self with ended := bm } n f view now patience
    let «end» ←
      notes.Notes.lowest_end { self with ended := bm } view now patience
    let i ← lift (UScalar.cast .U64 n)
    let i1 ← i - 1#u64
    let i2 ← lift (core.num.U64.saturating_sub «end» i1)
    let bm1 ← maps.keep bm i2 none
    ok (stalled, { self with ended := bm1 })
  else
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 self.ended view { entry with skipped := skips }
    let stalled ←
      notes.Notes.stalled { self with ended := bm } n f view now patience
    let «end» ←
      notes.Notes.lowest_end { self with ended := bm } view now patience
    let i ← lift (UScalar.cast .U64 n)
    let i1 ← i - 1#u64
    let i2 ← lift (core.num.U64.saturating_sub «end» i1)
    let bm1 ← maps.keep bm i2 none
    ok (stalled, { self with ended := bm1 })

end chain_locked
