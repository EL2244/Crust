-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
import Rust.ChainDesk.Funs.AllocSrcCollectionsBtreeMap
import Rust.ChainDesk.Funs.DeskMod
import Rust.Std.Extra.MapMore
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Seen}::lacked]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Seen.lacked (self : desk.heard.Seen) : Result Bool := do
  match self.lacks with
  | none => ok false
  | some lacks => ok lacks

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::new]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.new
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (length : Std.U64) (largest : Std.Usize) :
  Result (desk.heard.Heard P)
  := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U64 × (Std.U64 ×
      (Array Std.U8 48#usize))) desk.heard.Seen
  let bm1 ← alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U16 Std.U64
  let bm2 ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new P (alloc.vec.Vec ((Std.U64
      × (Std.U64 × (Array Std.U8 48#usize))) × Std.U32))
  ok { seen := bm, told := bm1, early := bm2, length, largest }

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::wait]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.wait
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) («from» : P)
  (key : (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) (size : Std.U32) :
  Result (desk.heard.Heard P)
  := do
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket P) corecmpOrdInst corecmpOrdInst self.early
      «from»
  let early ←
    match o with
    | none =>
      ok (alloc.vec.Vec.new ((Std.U64 × (Std.U64 × (Array Std.U8 48#usize))) ×
        Std.U32))
    | some early1 => ok early1
  let i := alloc.vec.Vec.len early
  let early1 ←
    if i < desk.RECENT
    then alloc.vec.Vec.push early (key, size)
    else ok early
  let t ← corecloneCloneInst.clone «from»
  let (_, bm1) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      corecmpOrdInst bm t early1
  ok { self with early := bm1 }

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::own]: loop body 0:
    Source: 'prepared/src/desk/heard.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.heard.Heard.own_loop.body
  (k : Std.U16)
  (iter : alloc.collections.btree.map.Iter (Std.U64 × (Std.U64 × (Array Std.U8
  48#usize))) desk.heard.Seen)
  (own : alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U64 × (Std.U64 ×
    (Array Std.U8 48#usize))) desk.heard.Seen) × (alloc.vec.Vec (Std.U64 ×
    (Std.U64 × (Array Std.U8 48#usize))))) (alloc.vec.Vec (Std.U64 × (Std.U64 ×
    (Array Std.U8 48#usize)))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done own)
  | some p =>
    let (key, seen) := p
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U16)
        core.cmp.OrdU16 core.cmp.OrdU16 seen.voters k
    if b
    then let own1 ← alloc.vec.Vec.push own key
         ok (cont (iter1, own1))
    else ok (cont (iter1, own))

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::own]: loop 0:
    Source: 'prepared/src/desk/heard.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.heard.Heard.own_loop
  (iter : alloc.collections.btree.map.Iter (Std.U64 × (Std.U64 × (Array Std.U8
  48#usize))) desk.heard.Seen) (k : Std.U16)
  (own : alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) :
  Result (alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize))))
  := do
  loop
    (fun (iter1, own1) => desk.heard.Heard.own_loop.body k iter1 own1)
    (iter, own)

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::own]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.own
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (k : Std.U16) :
  Result (alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize))))
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.seen
  desk.heard.Heard.own_loop iter k (alloc.vec.Vec.new (Std.U64 × (Std.U64 ×
    (Array Std.U8 48#usize))))

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::make_room]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.make_room
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (k : Std.U16) :
  Result (desk.heard.Heard P)
  := do
  let own ← desk.heard.Heard.own corecloneCloneInst corecmpOrdInst self k
  let i := alloc.vec.Vec.len own
  if i >= desk.RECENT
  then
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        (Std.U64 × (Array Std.U8 48#usize)))) own 0#usize
    let (o, bm) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket (Std.U64 × (Std.U64 × (Array Std.U8
        48#usize)))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8))) self.seen p
    match o with
    | none => ok { self with seen := bm }
    | some seen =>
      let (_, bm1) ←
        alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
          (core.borrow.Borrow.Blanket Std.U16) core.cmp.OrdU16 core.cmp.OrdU16
          seen.voters k
      let b ←
        alloc.collections.btree.map.BTreeMap.is_empty
          core.core.clone.CloneGlobal bm1
      if b
      then ok { self with seen := bm }
      else
        let p1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
            (Std.U64 × (Array Std.U8 48#usize)))) own 0#usize
        let (_, bm2) ←
          alloc.collections.btree.map.BTreeMap.insert
            core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
            (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd
            48#usize core.cmp.OrdU8))) bm p1 { seen with voters := bm1 }
        ok { self with seen := bm2 }
  else ok self

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::rises]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.rises
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (k : Std.U16) (view : Std.U64) :
  Result Bool
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U16) core.cmp.OrdU16 core.cmp.OrdU16
      self.told k
  match o with
  | none => ok true
  | some last => ok (last < view)

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::ahead]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.ahead
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (chain : desk.Chain P)
  («from» : P) (height : Std.U64) :
  Result Bool
  := do
  let i ← height / self.length
  let i1 ← chain.height + 1#u64
  let i2 ← i1 / self.length
  let i3 ← i2 + 1#u64
  if i = i3
  then
    let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global chain.names
    let s := alloc.vec.Vec.deref v
    let o ← desk.place corecmpOrdInst s «from»
    ok (core.option.Option.is_some o)
  else ok false

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::counts]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.counts
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (chain : desk.Chain P)
  (k : Std.U16) (key : (Std.U64 × (Std.U64 × (Array Std.U8 48#usize))))
  (size : Std.U32) :
  Result Bool
  := do
  let (i, (i1, _)) := key
  if i1 > chain.height
  then
    let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global chain.voters
    let i2 := alloc.vec.Vec.len v
    if i2 >= 4#usize
    then
      let i3 ← i1 / self.length
      let i4 ← chain.height + 1#u64
      let i5 ← i4 / self.length
      if i3 = i5
      then
        let i6 ← lift (UScalar.cast .Usize size)
        if i6 <= self.largest
        then desk.heard.Heard.rises corecloneCloneInst corecmpOrdInst self k i
        else ok false
      else ok false
    else ok false
  else ok false

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::note]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.note
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (n : Std.Usize) (k : Std.U16)
  (key : (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) (size : Std.U32) :
  Result ((Bool × Bool) × (desk.heard.Heard P))
  := do
  let (i, _) := key
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      core.cmp.OrdU16 self.told k i
  let self1 ←
    desk.heard.Heard.make_room corecloneCloneInst corecmpOrdInst
      { self with told := bm } k
  let (o, bm1) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U64 × (Std.U64 × (Array Std.U8
      48#usize)))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) self1.seen key
  let seen ←
    match o with
    | none =>
      do
      let bm2 ←
        alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U16 Std.U32
      ok ({ voters := bm2, lacks := none, asked := false } : desk.heard.Seen)
    | some seen1 => ok seen1
  let (_, bm2) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      core.cmp.OrdU16 seen.voters k size
  let news ← desk.heard.Seen.lacked { seen with voters := bm2 }
  let i1 ←
    alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal bm2
  let i2 ← chain_core.committee.faults n
  let ask ← if i1 > i2
            then ok (¬ seen.asked)
            else ok false
  let ask1 ← if seen.asked
             then ok true
             else ok ask
  let (_, bm3) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Pair.Insts.CoreCmpOrd
      core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))) bm1
      key { seen with voters := bm2, asked := ask1 }
  ok ((news, ask), { self1 with seen := bm3 })

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::have]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.have
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (chain : desk.Chain P)
  («from» : P) (key : (Std.U64 × (Std.U64 × (Array Std.U8 48#usize))))
  (size : Std.U32) :
  Result ((Bool × Bool) × (desk.heard.Heard P))
  := do
  let (_, (i, _)) := key
  let b ←
    desk.heard.Heard.ahead corecloneCloneInst corecmpOrdInst self chain «from»
      i
  if b
  then
    let self1 ←
      desk.heard.Heard.wait corecloneCloneInst corecmpOrdInst self «from» key
        size
    ok ((false, false), self1)
  else
    let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global chain.voters
    let s := alloc.vec.Vec.deref v
    let o ← desk.place corecmpOrdInst s «from»
    match o with
    | none => ok ((false, false), self)
    | some k =>
      let b1 ←
        desk.heard.Heard.counts corecloneCloneInst corecmpOrdInst self chain k
          key size
      if b1
      then
        let v1 ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global chain.voters
        let i1 := alloc.vec.Vec.len v1
        desk.heard.Heard.note corecloneCloneInst corecmpOrdInst self i1 k key
          size
      else ok ((false, false), self)

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::voted]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.voted
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P)
  (key : (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) :
  Result (desk.heard.Heard P)
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U64 × (Std.U64 × (Array Std.U8
      48#usize)))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) self.seen key
  match o with
  | none => let bm := get_mut_back none
            ok { self with seen := bm }
  | some seen =>
    let bm :=
      get_mut_back (some { seen with lacks := (some false), asked := true })
    ok { self with seen := bm }

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::taken]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.taken
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P)
  (key : (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) :
  Result (Bool × (desk.heard.Heard P))
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U64 × (Std.U64 × (Array Std.U8
      48#usize)))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) self.seen key
  match o with
  | none => let bm := get_mut_back none
            ok (false, { self with seen := bm })
  | some seen =>
    let bm := get_mut_back (some { seen with lacks := (some false) })
    ok (true, { self with seen := bm })

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::held]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.held
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P)
  (key : (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) (held : Bool) :
  Result (Bool × (desk.heard.Heard P))
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U64 × (Std.U64 × (Array Std.U8
      48#usize)))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) self.seen key
  match o with
  | none => let bm := get_mut_back none
            ok (false, { self with seen := bm })
  | some seen =>
    if seen.asked
    then
      let b := core.option.Option.is_none seen.lacks
      if b
      then
        let bm := get_mut_back (some { seen with lacks := (some (¬ held)) })
        ok (¬ held, { self with seen := bm })
      else let bm := get_mut_back o
           ok (false, { self with seen := bm })
    else let bm := get_mut_back o
         ok (false, { self with seen := bm })

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::finalized]: loop body 0:
    Source: 'prepared/src/desk/heard.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.heard.Heard.finalized_loop.body
  (height : Std.U64)
  (iter : alloc.collections.btree.map.Iter (Std.U64 × (Std.U64 × (Array Std.U8
  48#usize))) desk.heard.Seen)
  (gone : alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U64 × (Std.U64 ×
    (Array Std.U8 48#usize))) desk.heard.Seen) × (alloc.vec.Vec (Std.U64 ×
    (Std.U64 × (Array Std.U8 48#usize))))) (alloc.vec.Vec (Std.U64 × (Std.U64 ×
    (Array Std.U8 48#usize)))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done gone)
  | some p =>
    let ((i, (i1, a)), _) := p
    if i1 <= height
    then
      let gone1 ← alloc.vec.Vec.push gone (i, (i1, a))
      ok (cont (iter1, gone1))
    else ok (cont (iter1, gone))

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::finalized]: loop 0:
    Source: 'prepared/src/desk/heard.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.heard.Heard.finalized_loop
  (iter : alloc.collections.btree.map.Iter (Std.U64 × (Std.U64 × (Array Std.U8
  48#usize))) desk.heard.Seen) (height : Std.U64)
  (gone : alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) :
  Result (alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize))))
  := do
  loop
    (fun (iter1, gone1) => desk.heard.Heard.finalized_loop.body height iter1
      gone1)
    (iter, gone)

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::finalized]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.finalized
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (height : Std.U64) :
  Result (desk.heard.Heard P)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.seen
  let gone ←
    desk.heard.Heard.finalized_loop iter height (alloc.vec.Vec.new (Std.U64 ×
      (Std.U64 × (Array Std.U8 48#usize))))
  let s := alloc.vec.Vec.deref gone
  let bm ←
    streams.remove_all (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) self.seen s
  ok { self with seen := bm }

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::replay]: loop body 0:
    Source: 'prepared/src/desk/heard.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.heard.Heard.replay_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (chain : desk.Chain P) («from» : P)
  (told : Slice ((Std.U64 × (Std.U64 × (Array Std.U8 48#usize))) × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (self : desk.heard.Heard P)
  (asks : alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize))))
  (news : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.heard.Heard P)
    × (alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) × Bool)
    (Bool × (desk.heard.Heard P) × (alloc.vec.Vec (Std.U64 × (Std.U64 × (Array
    Std.U8 48#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (news, self, asks))
  | some i =>
    let (p, _) ← Slice.index_usize told i
    let (_, i1) ← Slice.index_usize told i
    let ((new, ask), self1) ←
      desk.heard.Heard.have corecloneCloneInst corecmpOrdInst self chain «from»
        p i1
    let news1 ← if news
                then ok true
                else ok new
    if ask
    then
      let (p1, _) ← Slice.index_usize told i
      let asks1 ← alloc.vec.Vec.push asks p1
      ok (cont (iter1, self1, asks1, news1))
    else ok (cont (iter1, self1, asks, news1))

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::replay]: loop 0:
    Source: 'prepared/src/desk/heard.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.heard.Heard.replay_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.heard.Heard P) (chain : desk.Chain P) («from» : P)
  (told : Slice ((Std.U64 × (Std.U64 × (Array Std.U8 48#usize))) × Std.U32))
  (asks : alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize))))
  (news : Bool) :
  Result (Bool × (desk.heard.Heard P) × (alloc.vec.Vec (Std.U64 × (Std.U64 ×
    (Array Std.U8 48#usize)))))
  := do
  loop
    (fun (iter1, self1, asks1, news1) => desk.heard.Heard.replay_loop.body
      corecloneCloneInst corecmpOrdInst chain «from» told iter1 self1 asks1
      news1)
    (iter, self, asks, news)

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::replay]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.replay
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (chain : desk.Chain P)
  («from» : P)
  (told : Slice ((Std.U64 × (Std.U64 × (Array Std.U8 48#usize))) × Std.U32))
  (asks : alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) :
  Result (Bool × (desk.heard.Heard P) × (alloc.vec.Vec (Std.U64 × (Std.U64 ×
    (Array Std.U8 48#usize)))))
  := do
  let i := Slice.len told
  desk.heard.Heard.replay_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i } self chain «from» told asks false

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::begin]: loop body 0:
    Source: 'prepared/src/desk/heard.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.heard.Heard.begin_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (chain : desk.Chain P)
  (iter : alloc.collections.btree.map.Iter P (alloc.vec.Vec ((Std.U64 ×
  (Std.U64 × (Array Std.U8 48#usize))) × Std.U32))) (self : desk.heard.Heard P)
  (news : Bool)
  (asks : alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter P (alloc.vec.Vec
    ((Std.U64 × (Std.U64 × (Array Std.U8 48#usize))) × Std.U32))) ×
    (desk.heard.Heard P) × Bool × (alloc.vec.Vec (Std.U64 × (Std.U64 × (Array
    Std.U8 48#usize))))) ((desk.heard.Heard P) × Bool × (alloc.vec.Vec (Std.U64
    × (Std.U64 × (Array Std.U8 48#usize))))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done (self, news, asks))
  | some p =>
    let («from», told) := p
    let s := alloc.vec.Vec.deref told
    let (new, self1, asks1) ←
      desk.heard.Heard.replay corecloneCloneInst corecmpOrdInst self chain
        «from» s asks
    if news
    then ok (cont (iter1, self1, true, asks1))
    else ok (cont (iter1, self1, new, asks1))

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::begin]: loop 0:
    Source: 'prepared/src/desk/heard.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.heard.Heard.begin_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P)
  (iter : alloc.collections.btree.map.Iter P (alloc.vec.Vec ((Std.U64 ×
  (Std.U64 × (Array Std.U8 48#usize))) × Std.U32))) (self : desk.heard.Heard P)
  (chain : desk.Chain P) (news : Bool)
  (asks : alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8 48#usize)))) :
  Result ((desk.heard.Heard P) × Bool × (alloc.vec.Vec (Std.U64 × (Std.U64 ×
    (Array Std.U8 48#usize)))))
  := do
  loop
    (fun (iter1, self1, news1, asks1) => desk.heard.Heard.begin_loop.body
      corecloneCloneInst corecmpOrdInst chain iter1 self1 news1 asks1)
    (iter, self, news, asks)

/-- [chain_prepared::desk::heard::{chain_prepared::desk::heard::Heard<P>}::begin]:
    Source: 'prepared/src/desk/heard.rs' -/
def _root_.chain_prepared.desk.heard.Heard.begin
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.heard.Heard P) (chain : desk.Chain P) :
  Result ((Bool × (alloc.vec.Vec (Std.U64 × (Std.U64 × (Array Std.U8
    48#usize))))) × (desk.heard.Heard P))
  := do
  let bm ←
    alloc.collections.btree.map.BTreeMap.clear core.core.clone.CloneGlobal
      self.told
  let (early, bm1) ←
    core.mem.take
      (alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault P
      (alloc.vec.Vec ((Std.U64 × (Std.U64 × (Array Std.U8 48#usize))) ×
      Std.U32))) self.early
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal early
  let (self1, news, asks) ←
    desk.heard.Heard.begin_loop corecloneCloneInst corecmpOrdInst iter
      { self with told := bm, early := bm1 } chain false (alloc.vec.Vec.new
      (Std.U64 × (Std.U64 × (Array Std.U8 48#usize))))
  ok ((news, asks), self1)

end chain_prepared
