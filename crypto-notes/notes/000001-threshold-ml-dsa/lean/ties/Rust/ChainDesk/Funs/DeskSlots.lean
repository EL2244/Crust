-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
import Rust.ChainDesk.Funs.DeskMod
import Rust.ChainDesk.Funs.DeskShelf
import Rust.ChainDesk.Funs.Streams
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::desk::slots::coded]: loop body 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.slots.coded_loop.body
  {P : Type}
  (iter : alloc.collections.btree.map.Iter (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize))
  (out : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
  48#usize)) Bool Global) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (P × (Std.U8 × (Array
    Std.U8 48#usize))) (Std.U64 × Std.Usize)) ×
    (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
    Bool Global)) (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) Bool Global))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let ((_, (i, a)), _) := p
    let i1 ← lift (i &&& streams.SHARD)
    if i1 != 0#u8
    then
      let i2 ← lift (~~~ streams.SHARD)
      let i3 ← lift (i &&& i2)
      let (_, out1) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd
          48#usize core.cmp.OrdU8)) out (i3, a) true
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [chain_prepared::desk::slots::coded]: loop 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.slots.coded_loop
  {P : Type}
  (iter : alloc.collections.btree.map.Iter (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize))
  (out : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
  48#usize)) Bool Global) :
  Result (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) Bool Global)
  := do
  loop
    (fun (iter1, out1) => desk.slots.coded_loop.body iter1 out1)
    (iter, out)

/-- [chain_prepared::desk::slots::coded]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.coded
  {P : Type}
  (wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize) Global) :
  Result (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) Bool Global)
  := do
  let out ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U8 × (Array Std.U8
      48#usize)) Bool
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      wanted
  desk.slots.coded_loop iter out

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::new]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.new
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) :
  Result (desk.slots.Slots P S)
  := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U8 × (Array Std.U8
      48#usize)) (Std.U64 × (Option S))
  ok
    {
      shards := bm,
      made := 0#u64,
      arrived :=
        (alloc.vec.Vec.new
          (P
          ×
          (Std.U8
          ×
          (Array
          Std.U8
          48#usize))
          ×
          (alloc.vec.Vec
          Std.U8)))
    }

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::seeks]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.seeks
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (self : desk.slots.Slots P S)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  alloc.collections.btree.map.BTreeMap.contains_key core.core.clone.CloneGlobal
    (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
    (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
    core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
    (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.shards «name»

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::arrive]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.arrive
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (self : desk.slots.Slots P S) (peer : P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (bytes1 : alloc.vec.Vec Std.U8)
  :
  Result (desk.slots.Slots P S)
  := do
  let v ← alloc.vec.Vec.push self.arrived (peer, «name», bytes1)
  ok { self with arrived := v }

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::close]: loop body 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.slots.Slots.close_loop.body
  {P : Type}
  (iter : alloc.vec.into_iter.IntoIter (P × (Std.U8 × (Array Std.U8 48#usize))
  × (alloc.vec.Vec Std.U8)))
  (v : alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)) × (alloc.vec.Vec
  Std.U8))) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter (P × (Std.U8 × (Array
    Std.U8 48#usize)) × (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec (P × (Std.U8
    × (Array Std.U8 48#usize)) × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (P ×
    (Std.U8 × (Array Std.U8 48#usize)) × (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done v)
  | some one =>
    let (_, (i, _), _) := one
    if i >= streams.TABLE
    then let v1 ← alloc.vec.Vec.push v one
         ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::close]: loop 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.slots.Slots.close_loop
  {P : Type}
  (iter : alloc.vec.into_iter.IntoIter (P × (Std.U8 × (Array Std.U8 48#usize))
  × (alloc.vec.Vec Std.U8)))
  (v : alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)) × (alloc.vec.Vec
  Std.U8))) :
  Result (alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)) ×
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v1) => desk.slots.Slots.close_loop.body iter1 v1)
    (iter, v)

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::close]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.close
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (self : desk.slots.Slots P S) :
  Result (desk.slots.Slots P S)
  := do
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (P × (Std.U8 × (Array
      Std.U8 48#usize)) × (alloc.vec.Vec Std.U8))) self.arrived
  let iter ← alloc.vec.IntoIteratorVec.into_iter v
  let v2 ← desk.slots.Slots.close_loop iter v1
  ok { self with arrived := v2 }

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::stands]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.stands
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (self : desk.slots.Slots P S)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (slot : Std.U64) :
  Result Bool
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.shards «name»
  match o with
  | none => ok false
  | some held => let (i, _) := held
                 ok (i = slot)

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::back]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.back
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (self : desk.slots.Slots P S)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (slot : Std.U64) (shards : S) :
  Result (desk.slots.Slots P S)
  := do
  let b ←
    desk.slots.Slots.stands corecloneCloneInst corecmpOrdInst
      coredefaultDefaultInst self «name» slot
  if b
  then
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) self.shards «name» (slot, some shards)
    ok { self with shards := bm }
  else ok self

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::unsought]: loop body 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.slots.Slots.unsought_loop.body
  {S : Type}
  (coded : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
  48#usize)) Bool Global)
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  (Std.U64 × (Option S)))
  (gone : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) (Std.U64 × (Option S))) × (alloc.vec.Vec (Std.U8 × (Array
    Std.U8 48#usize)))) (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done gone)
  | some p =>
    let («name», _) := p
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U8 ×
        (Array Std.U8 48#usize))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) coded «name»
    if b
    then ok (cont (iter1, gone))
    else let gone1 ← alloc.vec.Vec.push gone «name»
         ok (cont (iter1, gone1))

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::unsought]: loop 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.slots.Slots.unsought_loop
  {S : Type}
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  (Std.U64 × (Option S)))
  (coded : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
  48#usize)) Bool Global)
  (gone : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  := do
  loop
    (fun (iter1, gone1) => desk.slots.Slots.unsought_loop.body coded iter1
      gone1)
    (iter, gone)

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::unsought]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.unsought
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (self : desk.slots.Slots P S)
  (coded : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
  48#usize)) Bool Global) :
  Result (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.shards
  desk.slots.Slots.unsought_loop iter coded (alloc.vec.Vec.new (Std.U8 × (Array
    Std.U8 48#usize)))

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::seek]: loop body 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.slots.Slots.seek_loop.body
  {S : Type} (coredefaultDefaultInst : core.default.Default S) (i : Std.U64)
  (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (bm : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
  (Std.U64 × (Option S)) Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
    (Std.U64 × (Option S)) Global)) (alloc.collections.btree.map.BTreeMap
    (Std.U8 × (Array Std.U8 48#usize)) (Std.U64 × (Option S)) Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bm)
  | some i1 =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        (Array Std.U8 48#usize))) names i1
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U8 ×
        (Array Std.U8 48#usize))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) bm p
    if b
    then ok (cont (iter1, bm))
    else
      let p1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
          (Array Std.U8 48#usize))) names i1
      let t ← coredefaultDefaultInst.default
      let (_, bm1) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd
          48#usize core.cmp.OrdU8)) bm p1 (i, some t)
      ok (cont (iter1, bm1))

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::seek]: loop 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.slots.Slots.seek_loop
  {S : Type} (coredefaultDefaultInst : core.default.Default S)
  (iter : core.ops.range.Range Std.Usize)
  (bm : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
  (Std.U64 × (Option S)) Global) (i : Std.U64)
  (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) (Std.U64 × (Option S)) Global)
  := do
  loop
    (fun (iter1, bm1) => desk.slots.Slots.seek_loop.body coredefaultDefaultInst
      i names iter1 bm1)
    (iter, bm)

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::seek]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.seek
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (self : desk.slots.Slots P S)
  (wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize) Global) :
  Result (desk.slots.Slots P S)
  := do
  let coded ← desk.slots.coded wanted
  let gone ←
    desk.slots.Slots.unsought corecloneCloneInst corecmpOrdInst
      coredefaultDefaultInst self coded
  let s := alloc.vec.Vec.deref gone
  let bm ←
    streams.remove_all (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.shards s
  let names ←
    streams.keys (BuiltinClone (Std.U8 × (Array Std.U8 48#usize))) coded
  let i ← self.made + 1#u64
  let i1 := alloc.vec.Vec.len names
  let bm1 ←
    desk.slots.Slots.seek_loop coredefaultDefaultInst
      { start := 0#usize, «end» := i1 } bm i names
  ok { self with shards := bm1, made := i }

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::hand]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.hand
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (self : desk.slots.Slots P S)
  (p : ((desk.shelf.Shelf P) × (desk.Chain P)))
  (t : (P × (Std.U8 × (Array Std.U8 48#usize)) × (alloc.vec.Vec Std.U8)))
  (jobs : alloc.vec.Vec (desk.slots.Shard P S)) :
  Result ((desk.slots.Slots P S) × (alloc.vec.Vec (desk.slots.Shard P S)))
  := do
  let (shelf, chain) := p
  let (peer, «name», bytes1) := t
  let o ←
    desk.shelf.Shelf.committee corecloneCloneInst corecmpOrdInst shelf chain
      «name»
  match o with
  | none => ok (self, jobs)
  | some p1 =>
    let (_, names) := p1
    let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global names
    let s := alloc.vec.Vec.deref v
    let o1 ← desk.place corecmpOrdInst s peer
    match o1 with
    | none => ok (self, jobs)
    | some k =>
      let (o2, bm) ←
        alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
          (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd
          48#usize core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
          (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.shards «name»
      match o2 with
      | none => ok ({ self with shards := bm }, jobs)
      | some p2 =>
        let (slot, held) := p2
        let (_, bm1) ←
          alloc.collections.btree.map.BTreeMap.insert
            core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
            (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) bm «name» (slot,
            none)
        match held with
        | none =>
          let v1 ← alloc.vec.Vec.push self.arrived t
          ok ({ self with shards := bm1, arrived := v1 }, jobs)
        | some shards =>
          let v1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global names
          let i := alloc.vec.Vec.len v1
          let jobs1 ←
            alloc.vec.Vec.push jobs
              ({ peer, «name», shards, slot, n := i, k, bytes := bytes1 } :
              desk.slots.Shard P S)
          ok ({ self with shards := bm1 }, jobs1)

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::decode]: loop body 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.slots.Slots.decode_loop.body
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (shelf : desk.shelf.Shelf P) (chain : desk.Chain P)
  (iter : alloc.vec.into_iter.IntoIter (P × (Std.U8 × (Array Std.U8 48#usize))
  × (alloc.vec.Vec Std.U8))) (self : desk.slots.Slots P S)
  (jobs : alloc.vec.Vec (desk.slots.Shard P S)) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter (P × (Std.U8 × (Array
    Std.U8 48#usize)) × (alloc.vec.Vec Std.U8))) × (desk.slots.Slots P S) ×
    (alloc.vec.Vec (desk.slots.Shard P S))) ((alloc.vec.Vec (desk.slots.Shard P
    S)) × (desk.slots.Slots P S)))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done (jobs, self))
  | some one =>
    let (self1, jobs1) ←
      desk.slots.Slots.hand corecloneCloneInst corecmpOrdInst
        coredefaultDefaultInst self (shelf, chain) one jobs
    ok (cont (iter1, self1, jobs1))

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::decode]: loop 0:
    Source: 'prepared/src/desk/slots.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.slots.Slots.decode_loop
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S)
  (iter : alloc.vec.into_iter.IntoIter (P × (Std.U8 × (Array Std.U8 48#usize))
  × (alloc.vec.Vec Std.U8))) (self : desk.slots.Slots P S)
  (shelf : desk.shelf.Shelf P) (chain : desk.Chain P)
  (jobs : alloc.vec.Vec (desk.slots.Shard P S)) :
  Result ((alloc.vec.Vec (desk.slots.Shard P S)) × (desk.slots.Slots P S))
  := do
  loop
    (fun (iter1, self1, jobs1) => desk.slots.Slots.decode_loop.body
      corecloneCloneInst corecmpOrdInst coredefaultDefaultInst shelf chain
      iter1 self1 jobs1)
    (iter, self, jobs)

/-- [chain_prepared::desk::slots::{chain_prepared::desk::slots::Slots<P, S>}::decode]:
    Source: 'prepared/src/desk/slots.rs' -/
def _root_.chain_prepared.desk.slots.Slots.decode
  {P : Type} {S : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coredefaultDefaultInst :
  core.default.Default S) (self : desk.slots.Slots P S)
  (shelf : desk.shelf.Shelf P) (chain : desk.Chain P) :
  Result ((alloc.vec.Vec (desk.slots.Shard P S)) × (desk.slots.Slots P S))
  := do
  let (arrived, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (P × (Std.U8 × (Array
      Std.U8 48#usize)) × (alloc.vec.Vec Std.U8))) self.arrived
  let iter ← alloc.vec.IntoIteratorVec.into_iter arrived
  desk.slots.Slots.decode_loop corecloneCloneInst corecmpOrdInst
    coredefaultDefaultInst iter { self with arrived := v } shelf chain
    (alloc.vec.Vec.new (desk.slots.Shard P S))

end chain_prepared
