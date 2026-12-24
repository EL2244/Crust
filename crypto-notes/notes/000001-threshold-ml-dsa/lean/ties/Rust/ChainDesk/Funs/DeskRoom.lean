-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
import Rust.ChainDesk.Funs.AllocSrcCollectionsBtreeMap
import Rust.ChainDesk.Funs.DeskMod
import Rust.ChainDesk.Funs.DeskShelf
import Rust.ChainDesk.Funs.Streams
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.MapMore
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::desk::room::PARKED]
    Source: 'prepared/src/desk/room.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.desk.room.PARKED : Std.U64 := 256#u64

/-- [chain_prepared::desk::room::ROOM]
    Source: 'prepared/src/desk/room.rs' -/
@[global_simps, irreducible]
def _root_.chain_prepared.desk.room.ROOM : Result Std.Usize := do
  let i ← 2#usize * varve.setup.MAX_PARTIES
  i + 4#usize

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Out<P>}::new]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Out.new (P : Type) : Result (desk.room.Out P) := do
  ok
    {
      sends := (alloc.vec.Vec.new (P × streams.Message)),
      jobs := (alloc.vec.Vec.new (desk.room.Code P))
    }

/-- [chain_prepared::desk::room::drop_session]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.drop_session_loop.body
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  ((Std.U32 × Std.U8 × Std.U8) × Std.U64))
  (gone : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) ((Std.U32 × Std.U8 × Std.U8) × Std.U64)) × (alloc.vec.Vec
    (Std.U8 × (Array Std.U8 48#usize)))) (alloc.vec.Vec (Std.U8 × (Array Std.U8
    48#usize))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done gone)
  | some p =>
    let ((i, a), _) := p
    let i1 ← lift (~~~ streams.SHARD)
    let i2 ← lift (i &&& i1)
    if i2 < streams.TABLE
    then let gone1 ← alloc.vec.Vec.push gone (i, a)
         ok (cont (iter1, gone1))
    else ok (cont (iter1, gone))

/-- [chain_prepared::desk::room::drop_session]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.drop_session_loop
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  ((Std.U32 × Std.U8 × Std.U8) × Std.U64))
  (gone : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  := do
  loop
    (fun (iter1, gone1) => desk.room.drop_session_loop.body iter1 gone1)
    (iter, gone)

/-- [chain_prepared::desk::room::drop_session]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.drop_session
  (names : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
  48#usize)) ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global) :
  Result (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal names
  let gone ←
    desk.room.drop_session_loop iter (alloc.vec.Vec.new (Std.U8 × (Array Std.U8
      48#usize)))
  let s := alloc.vec.Vec.deref gone
  streams.remove_all (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
    (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) names s

/-- [chain_prepared::desk::room::send_all]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.send_all_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (peer : P)
  (iter : alloc.vec.into_iter.IntoIter streams.Message) (out : desk.room.Out P)
  :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter streams.Message) ×
    (desk.room.Out P)) (desk.room.Out P))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done out)
  | some chunk =>
    let t ← corecloneCloneInst.clone peer
    let v ← alloc.vec.Vec.push out.sends (t, chunk)
    ok (cont (iter1, { out with sends := v }))

/-- [chain_prepared::desk::room::send_all]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.send_all_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  (iter : alloc.vec.into_iter.IntoIter streams.Message) (out : desk.room.Out P)
  (peer : P) :
  Result (desk.room.Out P)
  := do
  loop
    (fun (iter1, out1) => desk.room.send_all_loop.body corecloneCloneInst peer
      iter1 out1)
    (iter, out)

/-- [chain_prepared::desk::room::send_all]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.send_all
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (out : desk.room.Out P)
  (peer : P) (chunks : alloc.vec.Vec streams.Message) :
  Result (desk.room.Out P)
  := do
  let iter ← alloc.vec.IntoIteratorVec.into_iter chunks
  desk.room.send_all_loop corecloneCloneInst iter out peer

/-- [chain_prepared::desk::room::offer]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.offer
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (shelf : desk.shelf.Shelf P) (chain : desk.Chain P)
  (peer : P) («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result ((Option bytes.bytes.Bytes) × (Option bytes.bytes.Bytes))
  := do
  let b ←
    desk.shelf.Shelf.allowed corecloneCloneInst corecmpOrdInst shelf chain peer
      «name»
  if b
  then desk.shelf.Shelf.offer corecloneCloneInst corecmpOrdInst shelf «name»
  else ok (none, none)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::new]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.new
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (me : P) :
  Result (desk.room.Room P)
  := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new P
      (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
      ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global)
  let bm1 ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (P × Std.U8) (Std.U8 ×
      (Array Std.U8 48#usize))
  ok { me, parked := bm, coding := bm1, turn := 0#u64 }

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::leave]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.leave
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) («from» : P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result ((Option ((Std.U32 × Std.U8 × Std.U8) × Std.U64)) × (desk.room.Room
    P))
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket P) corecmpOrdInst corecmpOrdInst self.parked
      «from»
  match o with
  | none => let bm := get_mut_back none
            ok (none, { self with parked := bm })
  | some names =>
    let (o1, names1) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) names «name»
    let bm := get_mut_back (some names1)
    ok (o1, { self with parked := bm })

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::waiting]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.waiting
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) («from» : P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (Option (Std.U32 × Std.U8 × Std.U8))
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket P) corecmpOrdInst corecmpOrdInst self.parked
      «from»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ←
      alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) val «name»
    match o1 with
    | none => ok none
    | some parked => let (t, _) := parked
                     ok (some t)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.U32 × Std.U8 × Std.U8) residual

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::codes]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.Room.codes_loop.body
  {P : Type} (piece : (Std.U8 × (Array Std.U8 48#usize)))
  (iter : alloc.collections.btree.map.Iter (P × Std.U8) (Std.U8 × (Array Std.U8
  48#usize))) (busy : Bool) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (P × Std.U8) (Std.U8 ×
    (Array Std.U8 48#usize))) × Bool) Bool)
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done busy)
  | some p =>
    let (_, coded) := p
    if busy
    then ok (cont (iter1, true))
    else
      let busy1 ←
        Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU8
          (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8)
          coded piece
      ok (cont (iter1, busy1))

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::codes]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.Room.codes_loop
  {P : Type}
  (iter : alloc.collections.btree.map.Iter (P × Std.U8) (Std.U8 × (Array Std.U8
  48#usize))) (piece : (Std.U8 × (Array Std.U8 48#usize))) (busy : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, busy1) => desk.room.Room.codes_loop.body piece iter1 busy1)
    (iter, busy)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::codes]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.codes
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P)
  (piece : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.coding
  desk.room.Room.codes_loop iter piece false

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::code]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.code
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P)
  (p : ((desk.shelf.Shelf P) × (desk.Chain P))) («from» : P)
  (piece : (Std.U8 × (Array Std.U8 48#usize))) (bytes1 : bytes.bytes.Bytes)
  (out : desk.room.Out P) :
  Result ((desk.room.Room P) × (desk.room.Out P))
  := do
  let (shelf, chain) := p
  let o ←
    desk.shelf.Shelf.committee corecloneCloneInst corecmpOrdInst shelf chain
      piece
  match o with
  | none => ok (self, out)
  | some p1 =>
    let (_, names) := p1
    let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global names
    let s := alloc.vec.Vec.deref v
    let o1 ← desk.place corecmpOrdInst s self.me
    match o1 with
    | none => ok (self, out)
    | some k =>
      let t ← corecloneCloneInst.clone «from»
      let i ← streams.lane piece
      let b ←
        alloc.collections.btree.map.BTreeMap.contains_key
          core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (P × Std.U8))
          (Pair.Insts.CoreCmpOrd corecmpOrdInst core.cmp.OrdU8)
          (Pair.Insts.CoreCmpOrd corecmpOrdInst core.cmp.OrdU8) self.coding (t,
          i)
      if b
      then ok (self, out)
      else
        let b1 ←
          desk.room.Room.codes corecloneCloneInst corecmpOrdInst self piece
        if b1
        then ok (self, out)
        else
          let (_, bm) ←
            alloc.collections.btree.map.BTreeMap.insert
              core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd corecmpOrdInst
              core.cmp.OrdU8) self.coding (t, i) piece
          let t1 ← corecloneCloneInst.clone «from»
          let v1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global names
          let i1 := alloc.vec.Vec.len v1
          let v2 ←
            alloc.vec.Vec.push out.jobs
              ({
                 peer := t1,
                 piece,
                 n := i1,
                 k,
                 data := bytes1,
                 turn := self.turn
               } : desk.room.Code P)
          ok ({ self with coding := bm }, { out with jobs := v2 })

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::park]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.park
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) («from» : P)
  («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (asked : Option (Std.U32 × Std.U8 × Std.U8)) (since : Std.U64) (fresh : Bool)
  :
  Result (desk.room.Room P)
  := do
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket P) corecmpOrdInst corecmpOrdInst self.parked
      «from»
  let parked ←
    match o with
    | none =>
      alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U8 × (Array Std.U8
        48#usize)) ((Std.U32 × Std.U8 × Std.U8) × Std.U64)
    | some parked1 => ok parked1
  let i ←
    alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal parked
  let i1 ← desk.room.ROOM
  let parked1 ←
    if i < i1
    then
      if fresh
      then
        match asked with
        | none => ok parked
        | some asked1 =>
          do
          let (_, parked2) ←
            alloc.collections.btree.map.BTreeMap.insert
              core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
              (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) parked «name»
              (asked1, since)
          ok parked2
      else ok parked
    else
      do
      let b ←
        alloc.collections.btree.map.BTreeMap.contains_key
          core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U8 ×
          (Array Std.U8 48#usize))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
          (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd
          48#usize core.cmp.OrdU8)) parked «name»
      if b
      then
        if fresh
        then
          match asked with
          | none => ok parked
          | some asked1 =>
            let (_, parked2) ←
              alloc.collections.btree.map.BTreeMap.insert
                core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd
                core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
                core.cmp.OrdU8)) parked «name» (asked1, since)
            ok parked2
        else ok parked
      else ok parked
  let t ← corecloneCloneInst.clone «from»
  let (_, bm1) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      corecmpOrdInst bm t parked1
  ok { self with parked := bm1 }

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::wait]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.wait
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (chain : desk.Chain P) (p : (P × (Std.U8 × (Array Std.U8 48#usize))))
  (t : ((Option (Std.U32 × Std.U8 × Std.U8)) × Std.U64 × Bool)) :
  Result (desk.room.Room P)
  := do
  let («from», «name») := p
  let (asked, since, fresh) := t
  let (i, a) := «name»
  let i1 ← lift (~~~ streams.SHARD)
  let i2 ← lift (i &&& i1)
  let stays : Bool ←
    if i2 < streams.TABLE
    then
      do
      let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global chain.names
      let s := alloc.vec.Vec.deref v
      let o ← desk.place corecmpOrdInst s «from»
      ok (core.option.Option.is_some o)
    else
      do
      let b ←
        desk.shelf.Shelf.allowed corecloneCloneInst corecmpOrdInst shelf chain
          «from» «name»
      if b
      then
        desk.shelf.Shelf.knows corecloneCloneInst corecmpOrdInst shelf chain
          (i2, a)
      else ok false
  if stays
  then
    desk.room.Room.park corecloneCloneInst corecmpOrdInst self «from» «name»
      asked since fresh
  else ok self

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::serve]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.serve
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (p : (P × (Std.U8 × (Array Std.U8 48#usize))))
  (p1 : ((Option (Std.U32 × Std.U8 × Std.U8)) × (Std.U32 × Std.U8 × Std.U8)))
  (bytes1 : bytes.bytes.Bytes) (out : desk.room.Out P) :
  Result (Bool × (desk.room.Room P) × (desk.shelf.Shelf P) × (desk.room.Out P))
  := do
  let («from», «name») := p
  let (waiting, asked) := p1
  let (chunks, s) ←
    streams.Streams.serve corecloneCloneInst corecmpOrdInst shelf.streams
      «from» «name» bytes1 asked
  let b ← alloc.vec.Vec.is_empty Global chunks
  if b
  then ok (false, self, { shelf with streams := s }, out)
  else
    let out1 ← desk.room.send_all corecloneCloneInst out «from» chunks
    let o ← streams.waits waiting asked true
    let b1 := core.option.Option.is_none o
    if b1
    then
      let (_, self1) ←
        desk.room.Room.leave corecloneCloneInst corecmpOrdInst self «from»
          «name»
      ok (true, self1, { shelf with streams := s }, out1)
    else ok (true, self, { shelf with streams := s }, out1)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::answer]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.answer
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (chain : desk.Chain P) (p : (P × (Std.U8 × (Array Std.U8 48#usize))))
  (t : ((Std.U32 × Std.U8 × Std.U8) × Std.U64 × Std.U64))
  (out : desk.room.Out P) :
  Result ((desk.room.Room P) × (desk.shelf.Shelf P) × (desk.room.Out P))
  := do
  let («from», «name») := p
  let (new, since, now) := t
  let waiting ←
    desk.room.Room.waiting corecloneCloneInst corecmpOrdInst self «from» «name»
  let asked ←
    streams.Streams.due corecloneCloneInst corecmpOrdInst shelf.streams «from»
      «name» waiting new
  let joined ← streams.waits waiting asked false
  let i ← since + desk.room.PARKED
  let (held, ready) ←
    desk.room.offer corecloneCloneInst corecmpOrdInst shelf chain «from» «name»
  match ready with
  | none =>
    match held with
    | none =>
      let self1 ←
        desk.room.Room.wait corecloneCloneInst corecmpOrdInst self shelf chain
          p (joined, since, now < i)
      ok (self1, shelf, out)
    | some bytes1 =>
      let (i1, a) := «name»
      let i2 ← lift (~~~ streams.SHARD)
      let i3 ← lift (i1 &&& i2)
      let (self1, out1) ←
        desk.room.Room.code corecloneCloneInst corecmpOrdInst self (shelf,
          chain) «from» (i3, a) bytes1 out
      let self2 ←
        desk.room.Room.wait corecloneCloneInst corecmpOrdInst self1 shelf chain
          p (joined, since, true)
      ok (self2, shelf, out1)
  | some bytes1 =>
    let (b, self1, shelf1, out1) ←
      desk.room.Room.serve corecloneCloneInst corecmpOrdInst self shelf p
        (waiting, asked) bytes1 out
    if b
    then ok (self1, shelf1, out1)
    else
      let self2 ←
        desk.room.Room.wait corecloneCloneInst corecmpOrdInst self1 shelf1
          chain p (joined, since, now < i)
      ok (self2, shelf1, out1)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::want]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.want
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (chain : desk.Chain P) (p : (P × (Std.U8 × (Array Std.U8 48#usize))))
  (t : ((Std.U32 × Std.U8 × Std.U8) × Std.U64 × Std.U64))
  (out : desk.room.Out P) :
  Result ((desk.room.Room P) × (desk.shelf.Shelf P) × (desk.room.Out P))
  := do
  let («from», «name») := p
  let (asked, _, _) := t
  let (i, a) := «name»
  let i1 ← lift (~~~ streams.SHARD)
  let i2 ← lift (i &&& i1)
  if i2 > streams.BLOCK
  then ok (self, shelf, out)
  else
    let (i3, i4, _) := asked
    if i4 = 0#u8
    then
      let (_, self1) ←
        desk.room.Room.leave corecloneCloneInst corecmpOrdInst self «from»
          «name»
      let t1 ← corecloneCloneInst.clone «from»
      let b ← bytes.bytes.Bytes.new
      let v ←
        alloc.vec.Vec.push out.sends (t1, streams.Message.Chunk «name» 0#u32
          0#u32 b)
      ok (self1, shelf, { out with sends := v })
    else
      if i2 = streams.BLOCK
      then
        let b ←
          desk.shelf.Shelf.holds corecloneCloneInst corecmpOrdInst shelf (i2,
            a)
        if b
        then
          desk.room.Room.answer corecloneCloneInst corecmpOrdInst self shelf
            chain p t out
        else
          let t1 ← corecloneCloneInst.clone «from»
          let b1 ← bytes.bytes.Bytes.new
          let v ←
            alloc.vec.Vec.push out.sends (t1, streams.Message.Chunk «name»
              core.num.U32.MAX i3 b1)
          ok (self, shelf, { out with sends := v })
      else
        desk.room.Room.answer corecloneCloneInst corecmpOrdInst self shelf
          chain p t out

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::again]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.again
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (chain : desk.Chain P) (p : (P × (Std.U8 × (Array Std.U8 48#usize))))
  (now : Std.U64) (out : desk.room.Out P) :
  Result ((desk.room.Room P) × (desk.shelf.Shelf P) × (desk.room.Out P))
  := do
  let («from», «name») := p
  let (o, self1) ←
    desk.room.Room.leave corecloneCloneInst corecmpOrdInst self «from» «name»
  match o with
  | none => ok (self1, shelf, out)
  | some p1 =>
    let (asked, since) := p1
    desk.room.Room.want corecloneCloneInst corecmpOrdInst self1 shelf chain p
      (asked, since, now) out

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::waiters]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.Room.waiters_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (peer : P) (shard : (Std.U8 × (Array Std.U8 48#usize)))
  (iter : alloc.collections.btree.map.Iter P
  (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
  ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global)) (out : alloc.vec.Vec P) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter P
    (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
    ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global)) × (alloc.vec.Vec P))
    (alloc.vec.Vec P))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (other, names) := p
    let b ← corecmpOrdInst.eqInst.partialEqInst.eq other peer
    if b
    then
      let t ← corecloneCloneInst.clone other
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))
    else
      let b1 ←
        alloc.collections.btree.map.BTreeMap.contains_key
          core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U8 ×
          (Array Std.U8 48#usize))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
          (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd
          48#usize core.cmp.OrdU8)) names shard
      if b1
      then
        let t ← corecloneCloneInst.clone other
        let out1 ← alloc.vec.Vec.push out t
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::waiters]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.Room.waiters_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P)
  (iter : alloc.collections.btree.map.Iter P
  (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
  ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global)) (peer : P)
  (shard : (Std.U8 × (Array Std.U8 48#usize))) (out : alloc.vec.Vec P) :
  Result (alloc.vec.Vec P)
  := do
  loop
    (fun (iter1, out1) => desk.room.Room.waiters_loop.body corecloneCloneInst
      corecmpOrdInst peer shard iter1 out1)
    (iter, out)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::waiters]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.waiters
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (peer : P)
  (shard : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (alloc.vec.Vec P)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.parked
  desk.room.Room.waiters_loop corecloneCloneInst corecmpOrdInst iter peer shard
    (alloc.vec.Vec.new P)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::free]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.free
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P)
  (p : ((desk.shelf.Shelf P) × (desk.Chain P))) (other : P)
  (done1 : (Std.U8 × (Array Std.U8 48#usize)))
  (next : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  let (shelf, chain) := p
  let (i, a) := next
  let i1 ← lift (~~~ streams.SHARD)
  let i2 ← lift (i &&& i1)
  let i3 ← lift (i &&& streams.SHARD)
  if i3 != 0#u8
  then
    let i4 ← streams.lane (i2, a)
    let i5 ← streams.lane done1
    if i4 = i5
    then
      let b ←
        Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqU8
          (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8)
          (i2, a) done1
      if b
      then
        let b1 ←
          desk.room.Room.codes corecloneCloneInst corecmpOrdInst self (i2, a)
        if b1
        then ok false
        else
          let b2 ←
            desk.shelf.Shelf.uncoded corecloneCloneInst corecmpOrdInst shelf
              (i2, a)
          if b2
          then
            desk.shelf.Shelf.allowed corecloneCloneInst corecmpOrdInst shelf
              chain other next
          else ok false
      else ok false
    else ok false
  else ok false

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::names]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.names
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (other : P) :
  Result (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket P) corecmpOrdInst corecmpOrdInst self.parked
      other
  match o with
  | none => ok (alloc.vec.Vec.new (Std.U8 × (Array Std.U8 48#usize)))
  | some names =>
    streams.keys (BuiltinClone (Std.U8 × (Array Std.U8 48#usize))) names

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::next]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.Room.next_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (s : desk.shelf.Shelf P)
  (c : desk.Chain P) (other : P) (done1 : (Std.U8 × (Array Std.U8 48#usize)))
  (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (next : Option (Std.U8 × (Array Std.U8 48#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Std.U8 ×
    (Array Std.U8 48#usize)))) (Option (Std.U8 × (Array Std.U8 48#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some i =>
    let b := core.option.Option.is_none next
    if b
    then
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
          (Array Std.U8 48#usize))) names i
      let b1 ←
        desk.room.Room.free corecloneCloneInst corecmpOrdInst self (s, c) other
          done1 p
      if b1
      then
        let p1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
            (Array Std.U8 48#usize))) names i
        ok (cont (iter1, some p1))
      else ok (cont (iter1, next))
    else ok (cont (iter1, next))

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::next]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.Room.next_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.room.Room P) (s : desk.shelf.Shelf P) (c : desk.Chain P)
  (other : P) (done1 : (Std.U8 × (Array Std.U8 48#usize)))
  (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  (next : Option (Std.U8 × (Array Std.U8 48#usize))) :
  Result (Option (Std.U8 × (Array Std.U8 48#usize)))
  := do
  loop
    (fun (iter1, next1) => desk.room.Room.next_loop.body corecloneCloneInst
      corecmpOrdInst self s c other done1 names iter1 next1)
    (iter, next)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::next]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.next
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P)
  (held : ((desk.shelf.Shelf P) × (desk.Chain P))) (other : P)
  (done1 : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (Option (Std.U8 × (Array Std.U8 48#usize)))
  := do
  let (s, c) := held
  let names ← desk.room.Room.names corecloneCloneInst corecmpOrdInst self other
  let i := alloc.vec.Vec.len names
  desk.room.Room.next_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i } self s c other done1 names none

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::go_on]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.go_on
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (chain : desk.Chain P) (p : (P × (Std.U8 × (Array Std.U8 48#usize))))
  (now : Std.U64) (out : desk.room.Out P) :
  Result ((desk.room.Room P) × (desk.shelf.Shelf P) × (desk.room.Out P))
  := do
  let (other, done1) := p
  let next ←
    desk.room.Room.next corecloneCloneInst corecmpOrdInst self (shelf, chain)
      other done1
  let (i, a) := done1
  let i1 ← lift (i ||| streams.SHARD)
  let (self1, shelf1, out1) ←
    desk.room.Room.again corecloneCloneInst corecmpOrdInst self shelf chain
      (other, (i1, a)) now out
  match next with
  | none => ok (self1, shelf1, out1)
  | some next1 =>
    desk.room.Room.again corecloneCloneInst corecmpOrdInst self1 shelf1 chain
      (other, next1) now out1

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::coded]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.Room.coded_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (chain : desk.Chain P) (i : Std.U8)
  (a : Array Std.U8 48#usize) (now : Std.U64) (waiters : alloc.vec.Vec P)
  (iter : core.ops.range.Range Std.Usize) (self : desk.room.Room P)
  (shelf : desk.shelf.Shelf P) (out : desk.room.Out P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.room.Room P) ×
    (desk.shelf.Shelf P) × (desk.room.Out P)) ((desk.room.Out P) ×
    (desk.room.Room P) × (desk.shelf.Shelf P)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self, shelf))
  | some i1 =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice P) waiters i1
    let (self1, shelf1, out1) ←
      desk.room.Room.go_on corecloneCloneInst corecmpOrdInst self shelf chain
        (t, (i, a)) now out
    ok (cont (iter1, self1, shelf1, out1))

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::coded]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.Room.coded_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.room.Room P) (shelf : desk.shelf.Shelf P) (chain : desk.Chain P)
  (i : Std.U8) (a : Array Std.U8 48#usize) (now : Std.U64)
  (waiters : alloc.vec.Vec P) (out : desk.room.Out P) :
  Result ((desk.room.Out P) × (desk.room.Room P) × (desk.shelf.Shelf P))
  := do
  loop
    (fun (iter1, self1, shelf1, out1) => desk.room.Room.coded_loop.body
      corecloneCloneInst corecmpOrdInst chain i a now waiters iter1 self1
      shelf1 out1)
    (iter, self, shelf, out)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::coded]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.coded
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (chain : desk.Chain P)
  (t : (P × (Std.U8 × (Array Std.U8 48#usize)) × bytes.bytes.Bytes))
  (now : Std.U64) :
  Result ((desk.room.Out P) × (desk.room.Room P) × (desk.shelf.Shelf P))
  := do
  let (peer, piece, bytes1) := t
  let t1 ← corecloneCloneInst.clone peer
  let i ← streams.lane piece
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (P × Std.U8)) (Pair.Insts.CoreCmpOrd
      corecmpOrdInst core.cmp.OrdU8) (Pair.Insts.CoreCmpOrd corecmpOrdInst
      core.cmp.OrdU8) self.coding (t1, i)
  let shelf1 ←
    desk.shelf.Shelf.fragment corecloneCloneInst corecmpOrdInst shelf piece
      bytes1
  let (i1, a) := piece
  let i2 ← lift (i1 ||| streams.SHARD)
  let waiters ←
    desk.room.Room.waiters corecloneCloneInst corecmpOrdInst
      { self with coding := bm } peer (i2, a)
  let out ← desk.room.Out.new P
  let i3 := alloc.vec.Vec.len waiters
  desk.room.Room.coded_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i3 } { self with coding := bm } shelf1 chain
    i1 a now waiters out

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::ended]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.ended
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P)
  (piece : (Std.U8 × (Array Std.U8 48#usize))) (turn : Std.U64) :
  Result Bool
  := do
  let (i, _) := piece
  if i < streams.TABLE
  then ok (turn != self.turn)
  else ok false

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::made]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.made
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (chain : desk.Chain P)
  (made : (P × (Std.U8 × (Array Std.U8 48#usize)) × bytes.bytes.Bytes))
  (p : (Std.U64 × Std.U64)) :
  Result ((desk.room.Out P) × (desk.room.Room P) × (desk.shelf.Shelf P))
  := do
  let (turn, now) := p
  let (_, p1, _) := made
  let b ← desk.room.Room.ended corecloneCloneInst corecmpOrdInst self p1 turn
  if b
  then let o ← desk.room.Out.new P
       ok (o, self, shelf)
  else
    desk.room.Room.coded corecloneCloneInst corecmpOrdInst self shelf chain
      made now

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::retry_all]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.Room.retry_all_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (chain : desk.Chain P) (now : Std.U64) (peer : P)
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  ((Std.U32 × Std.U8 × Std.U8) × Std.U64)) (self : desk.room.Room P)
  (shelf : desk.shelf.Shelf P) (out : desk.room.Out P) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) ((Std.U32 × Std.U8 × Std.U8) × Std.U64)) ×
    (desk.room.Room P) × (desk.shelf.Shelf P) × (desk.room.Out P))
    ((desk.room.Room P) × (desk.shelf.Shelf P) × (desk.room.Out P)))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done (self, shelf, out))
  | some p =>
    let («name», (t, i)) := p
    let (self1, shelf1, out1) ←
      desk.room.Room.want corecloneCloneInst corecmpOrdInst self shelf chain
        (peer, «name») (t, i, now) out
    ok (cont (iter1, self1, shelf1, out1))

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::retry_all]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.Room.retry_all_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P)
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  ((Std.U32 × Std.U8 × Std.U8) × Std.U64)) (self : desk.room.Room P)
  (shelf : desk.shelf.Shelf P) (chain : desk.Chain P) (now : Std.U64)
  (out : desk.room.Out P) (peer : P) :
  Result ((desk.room.Room P) × (desk.shelf.Shelf P) × (desk.room.Out P))
  := do
  loop
    (fun (iter1, self1, shelf1, out1) => desk.room.Room.retry_all_loop.body
      corecloneCloneInst corecmpOrdInst chain now peer iter1 self1 shelf1 out1)
    (iter, self, shelf, out)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::retry_all]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.retry_all
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (chain : desk.Chain P)
  (p : (P × (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
  48#usize)) ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global))) (now : Std.U64)
  (out : desk.room.Out P) :
  Result ((desk.room.Room P) × (desk.shelf.Shelf P) × (desk.room.Out P))
  := do
  let (peer, names) := p
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal names
  desk.room.Room.retry_all_loop corecloneCloneInst corecmpOrdInst iter self
    shelf chain now out peer

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::retry]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.Room.retry_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (chain : desk.Chain P) (now : Std.U64)
  (iter : alloc.collections.btree.map.Iter P
  (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
  ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global)) (self : desk.room.Room P)
  (shelf : desk.shelf.Shelf P) (out : desk.room.Out P) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter P
    (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
    ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global)) × (desk.room.Room P) ×
    (desk.shelf.Shelf P) × (desk.room.Out P)) ((desk.room.Out P) ×
    (desk.room.Room P) × (desk.shelf.Shelf P)))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done (out, self, shelf))
  | some p =>
    let (self1, shelf1, out1) ←
      desk.room.Room.retry_all corecloneCloneInst corecmpOrdInst self shelf
        chain p now out
    ok (cont (iter1, self1, shelf1, out1))

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::retry]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.Room.retry_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P)
  (iter : alloc.collections.btree.map.Iter P
  (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
  ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global)) (self : desk.room.Room P)
  (shelf : desk.shelf.Shelf P) (chain : desk.Chain P) (now : Std.U64)
  (out : desk.room.Out P) :
  Result ((desk.room.Out P) × (desk.room.Room P) × (desk.shelf.Shelf P))
  := do
  loop
    (fun (iter1, self1, shelf1, out1) => desk.room.Room.retry_loop.body
      corecloneCloneInst corecmpOrdInst chain now iter1 self1 shelf1 out1)
    (iter, self, shelf, out)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::retry]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.retry
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (shelf : desk.shelf.Shelf P)
  (chain : desk.Chain P) (now : Std.U64) :
  Result ((desk.room.Out P) × (desk.room.Room P) × (desk.shelf.Shelf P))
  := do
  let (parked, bm) ←
    core.mem.take
      (alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault P
      (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
      ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global)) self.parked
  let out ← desk.room.Out.new P
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      parked
  desk.room.Room.retry_loop corecloneCloneInst corecmpOrdInst iter
    { self with parked := bm } shelf chain now out

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::close_one]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.close_one
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) (peer : P) :
  Result (desk.room.Room P)
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket P) corecmpOrdInst corecmpOrdInst self.parked
      peer
  match o with
  | none => let bm := get_mut_back none
            ok { self with parked := bm }
  | some names =>
    let names1 ← desk.room.drop_session names
    let bm := get_mut_back (some names1)
    ok { self with parked := bm }

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::close_all]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.Room.close_all_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (peers : alloc.vec.Vec P)
  (iter : core.ops.range.Range Std.Usize) (self : desk.room.Room P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.room.Room P))
    (desk.room.Room P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice P) peers i
    let self1 ←
      desk.room.Room.close_one corecloneCloneInst corecmpOrdInst self t
    ok (cont (iter1, self1))

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::close_all]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.Room.close_all_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.room.Room P) (peers : alloc.vec.Vec P) :
  Result (desk.room.Room P)
  := do
  loop
    (fun (iter1, self1) => desk.room.Room.close_all_loop.body
      corecloneCloneInst corecmpOrdInst peers iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::close_all]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.close_all
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) :
  Result (desk.room.Room P)
  := do
  let peers ← streams.keys corecloneCloneInst self.parked
  let i := alloc.vec.Vec.len peers
  desk.room.Room.close_all_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i } self peers

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::ending]: loop body 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.room.Room.ending_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  (iter : alloc.collections.btree.map.Iter (P × Std.U8) (Std.U8 × (Array Std.U8
  48#usize))) (gone : alloc.vec.Vec (P × Std.U8)) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (P × Std.U8) (Std.U8 ×
    (Array Std.U8 48#usize))) × (alloc.vec.Vec (P × Std.U8))) (alloc.vec.Vec (P
    × Std.U8)))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done gone)
  | some p =>
    let (key, (i, _)) := p
    if i < streams.TABLE
    then
      let (t, i1) := key
      let t1 ← corecloneCloneInst.clone t
      let gone1 ← alloc.vec.Vec.push gone (t1, i1)
      ok (cont (iter1, gone1))
    else ok (cont (iter1, gone))

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::ending]: loop 0:
    Source: 'prepared/src/desk/room.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.room.Room.ending_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  (iter : alloc.collections.btree.map.Iter (P × Std.U8) (Std.U8 × (Array Std.U8
  48#usize))) (gone : alloc.vec.Vec (P × Std.U8)) :
  Result (alloc.vec.Vec (P × Std.U8))
  := do
  loop
    (fun (iter1, gone1) => desk.room.Room.ending_loop.body corecloneCloneInst
      iter1 gone1)
    (iter, gone)

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::ending]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.ending
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) :
  Result (alloc.vec.Vec (P × Std.U8))
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.coding
  desk.room.Room.ending_loop corecloneCloneInst iter (alloc.vec.Vec.new (P ×
    Std.U8))

/-- [chain_prepared::desk::room::{chain_prepared::desk::room::Room<P>}::close]:
    Source: 'prepared/src/desk/room.rs' -/
def _root_.chain_prepared.desk.room.Room.close
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.room.Room P) :
  Result (desk.room.Room P)
  := do
  let gone ← desk.room.Room.ending corecloneCloneInst corecmpOrdInst self
  let s := alloc.vec.Vec.deref gone
  let bm ←
    streams.remove_all (Pair.Insts.CoreCmpOrd corecmpOrdInst core.cmp.OrdU8)
      self.coding s
  let i ← self.turn + 1#u64
  desk.room.Room.close_all corecloneCloneInst corecmpOrdInst
    { self with coding := bm, turn := i }

end chain_prepared
