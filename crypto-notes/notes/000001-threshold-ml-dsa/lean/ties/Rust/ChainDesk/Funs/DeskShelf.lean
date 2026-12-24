-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
import Rust.ChainDesk.Funs.BytesSrcBytes
import Rust.ChainDesk.Funs.CoreSrcOption
import Rust.ChainDesk.Funs.DeskMod
import Rust.ChainDesk.Funs.Streams
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.VecDeque
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::holds]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.holds
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  alloc.collections.btree.map.BTreeMap.contains_key core.core.clone.CloneGlobal
    (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
    (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
    core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
    (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.pieces «name»

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::data]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.data
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (Option bytes.bytes.Bytes)
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.pieces «name»
  match o with
  | none => ok none
  | some piece =>
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone piece.data
    ok (some b)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::head]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.head
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (post : board.Post) :
  Result (Option bytes.bytes.Bytes)
  := do
  let o ←
    desk.shelf.Shelf.data corecloneCloneInst corecmpOrdInst self (streams.HEAD,
      post.digest)
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref val
    let b ← posts.fits setup post s
    if b
    then ok (some val)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      bytes.bytes.Bytes residual

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::part]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.part
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (post : board.Post) (reader : Std.U16) :
  Result (core.result.Result bytes.bytes.Bytes (Option (Std.U8 × (Array Std.U8
    48#usize))))
  := do
  let o ←
    desk.shelf.Shelf.head corecloneCloneInst corecmpOrdInst self setup post
  match o with
  | none =>
    let b ←
      desk.shelf.Shelf.holds corecloneCloneInst corecmpOrdInst self
        (streams.HEAD, post.digest)
    if b
    then ok (core.result.Result.Err none)
    else ok (core.result.Result.Err (some (streams.HEAD, post.digest)))
  | some signed =>
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref signed
    let o1 ← posts.part s reader
    match o1 with
    | none => let b ← bytes.bytes.Bytes.new
              ok (core.result.Result.Ok b)
    | some digest =>
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let a ← varve.log.part_digest s1
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 digest a
      if b
      then let b1 ← bytes.bytes.Bytes.new
           ok (core.result.Result.Ok b1)
      else
        let o2 ←
          desk.shelf.Shelf.data corecloneCloneInst corecmpOrdInst self
            (streams.PART, digest)
        match o2 with
        | none => ok (core.result.Result.Err (some (streams.PART, digest)))
        | some bytes1 =>
          let i ← bytes.bytes.Bytes.len bytes1
          let i1 ← board.max_part setup post.step
          if i <= i1
          then ok (core.result.Result.Ok bytes1)
          else ok (core.result.Result.Err none)

/-- [chain_prepared::desk::shelf::stand]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.stand (stage : board.Stage) : Result Bool := do
  let b ← board.Stage.Insts.CoreCmpPartialEqStage.eq stage board.Stage.Shows
  if b
  then ok true
  else board.Stage.Insts.CoreCmpPartialEqStage.eq stage board.Stage.Bundles

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::allowed]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.allowed
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (chain : desk.Chain P) 
  (peer : P) («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  let (i, _) := «name»
  let i1 ← lift (~~~ streams.SHARD)
  let i2 ← lift (i &&& i1)
  if i2 >= streams.TABLE
  then let i3 ← lift (i &&& streams.SHARD)
       ok (i3 != 0#u8)
  else
    let (readers, _) ←
      streams.get_or (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) (BuiltinCopy
        (Std.U128 × Std.U16)) self.open «name» (0#u128, 0#u16)
    if readers = 0#u128
    then ok false
    else
      let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global chain.names
      let s := alloc.vec.Vec.deref v
      let o ← desk.place corecmpOrdInst s peer
      match o with
      | none => ok false
      | some j =>
        let i3 ← board.only j
        let i4 ← lift (readers &&& i3)
        ok (i4 != 0#u128)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::offer]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.offer
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result ((Option bytes.bytes.Bytes) × (Option bytes.bytes.Bytes))
  := do
  let (i, a) := «name»
  let i1 ← lift (~~~ streams.SHARD)
  let i2 ← lift (i &&& i1)
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.pieces (i2, a)
  match o with
  | none => ok (none, none)
  | some piece =>
    let i3 ← lift (i &&& streams.SHARD)
    let ready ←
      if i3 = 0#u8
      then
        do
        let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone piece.data
        ok (some b)
      else
        core.option.Option.Insts.CoreCloneClone.clone
          bytes.bytes.Bytes.Insts.CoreCloneClone piece.fragment
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone piece.data
    ok (some b, ready)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::voters]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.voters_loop.body
  {P : Type}
  (vd : alloc.collections.vec_deque.VecDeque ((Array Std.U8 48#usize) ×
  (alloc.sync.Arc (alloc.vec.Vec P))) Global) (digest : Array Std.U8 48#usize)
  (iter : core.ops.range.Range Std.Usize)
  (found : Option (alloc.sync.Arc (alloc.vec.Vec P))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    (alloc.sync.Arc (alloc.vec.Vec P)))) (Option (alloc.sync.Arc (alloc.vec.Vec
    P))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let b := core.option.Option.is_none found
    if b
    then
      let (a, _) ←
        alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
          vd i
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a digest
      if b1
      then
        let (_, a1) ←
          alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
            vd i
        let a2 ←
          alloc.sync.Arc.Insts.CoreCloneClone.clone
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone a1
        ok (cont (iter1, some a2))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::voters]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.voters_loop
  {P : Type} (iter : core.ops.range.Range Std.Usize)
  (vd : alloc.collections.vec_deque.VecDeque ((Array Std.U8 48#usize) ×
  (alloc.sync.Arc (alloc.vec.Vec P))) Global) (digest : Array Std.U8 48#usize)
  (found : Option (alloc.sync.Arc (alloc.vec.Vec P))) :
  Result (Option (alloc.sync.Arc (alloc.vec.Vec P)))
  := do
  loop
    (fun (iter1, found1) => desk.shelf.Shelf.voters_loop.body vd digest iter1
      found1)
    (iter, found)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::voters]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.voters
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (digest : Array Std.U8 48#usize)
  :
  Result (Option (alloc.sync.Arc (alloc.vec.Vec P)))
  := do
  let i ← alloc.collections.vec_deque.VecDeque.len self.voted
  desk.shelf.Shelf.voters_loop { start := 0#usize, «end» := i } self.voted
    digest none

/-- [chain_prepared::desk::shelf::names]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.names
  (roots : board.Roots) («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  let (i, a) := «name»
  let o ← if i = streams.TABLE
          then ok roots.table
          else ok roots.keys
  match o with
  | none => ok false
  | some root =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 root a

/-- [chain_prepared::desk::shelf::coming]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.coming_loop.body
  {P : Type} («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (iter : alloc.collections.btree.map.Iter Std.U64 (service.Coming P))
  (found : Option (Std.U64 × (alloc.sync.Arc (alloc.vec.Vec P)))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Std.U64
    (service.Coming P)) × (Option (Std.U64 × (alloc.sync.Arc (alloc.vec.Vec
    P))))) (Option (Std.U64 × (alloc.sync.Arc (alloc.vec.Vec P)))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done found)
  | some p =>
    let (epoch, coming) := p
    let b := core.option.Option.is_none found
    if b
    then
      let b1 ← desk.shelf.names coming.roots «name»
      if b1
      then
        let a ←
          alloc.sync.Arc.Insts.CoreCloneClone.clone
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone coming.names
        ok (cont (iter1, some (epoch, a)))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [chain_prepared::desk::shelf::coming]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.coming_loop
  {P : Type}
  (iter : alloc.collections.btree.map.Iter Std.U64 (service.Coming P))
  («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (found : Option (Std.U64 × (alloc.sync.Arc (alloc.vec.Vec P)))) :
  Result (Option (Std.U64 × (alloc.sync.Arc (alloc.vec.Vec P))))
  := do
  loop
    (fun (iter1, found1) => desk.shelf.coming_loop.body «name» iter1 found1)
    (iter, found)

/-- [chain_prepared::desk::shelf::coming]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.coming
  {P : Type}
  (named : alloc.collections.btree.map.BTreeMap Std.U64 (service.Coming P)
  Global) («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (Option (Std.U64 × (alloc.sync.Arc (alloc.vec.Vec P))))
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal named
  desk.shelf.coming_loop iter «name» none

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::committee]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.committee
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (chain : desk.Chain P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (Option (Std.U64 × (alloc.sync.Arc (alloc.vec.Vec P))))
  := do
  let (i, a) := «name»
  if i < streams.TABLE
  then
    match chain.session with
    | none => ok none
    | some session =>
      let i1 ← lift (core.convert.num.FromU64U16.from session.round)
      let i2 ← i1 + 1#u64
      let a1 ←
        alloc.sync.Arc.Insts.CoreCloneClone.clone
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone chain.names
      ok (some (i2, a1))
  else
    if i = streams.BLOCK
    then
      let o ← desk.shelf.Shelf.voters corecloneCloneInst corecmpOrdInst self a
      match o with
      | none =>
        let a1 ←
          alloc.sync.Arc.Insts.CoreCloneClone.clone
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone chain.voters
        ok (some (0#u64, a1))
      | some voters => ok (some (0#u64, voters))
    else desk.shelf.coming chain.named «name»

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::knows]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.knows
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (chain : desk.Chain P)
  (piece : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  let b ← desk.shelf.Shelf.holds corecloneCloneInst corecmpOrdInst self piece
  if b
  then ok true
  else
    let (i, _) := piece
    if i != streams.BLOCK
    then
      let o ←
        desk.shelf.Shelf.committee corecloneCloneInst corecmpOrdInst self chain
          piece
      ok (core.option.Option.is_some o)
    else ok false

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::uncoded]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.uncoded
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.pieces «name»
  match o with
  | none => ok false
  | some piece => ok (core.option.Option.is_none piece.fragment)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::fragment]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.fragment
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (bytes1 : bytes.bytes.Bytes) :
  Result (desk.shelf.Shelf P)
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.pieces «name»
  match o with
  | none => let bm := get_mut_back none
            ok { self with pieces := bm }
  | some piece =>
    let bm := get_mut_back (some { piece with fragment := (some bytes1) })
    ok { self with pieces := bm }

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Unbundle}::run]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Unbundle.run
  (self : desk.shelf.Unbundle) :
  Result (Option (alloc.vec.Vec ((Array Std.U8 48#usize) × bytes.bytes.Bytes)))
  := do
  let i ← bytes.bytes.Bytes.len self.bundle
  let i1 ← lift (UScalar.cast .Usize self.size)
  if i != i1
  then ok none
  else
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref self.signed
    posts.unbundle self.bundle s self.owed self.most

/-- [chain_prepared::desk::shelf::stays]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.stays
  (kind : Std.U8) («at» : Std.U64) (round : Option Std.U64) (epoch : Std.U64) :
  Result Bool
  := do
  if kind >= streams.TABLE
  then if kind = streams.BLOCK
       then ok true
       else ok («at» >= epoch)
  else match round with
       | none => ok false
       | some round1 => ok («at» >= round1)

/-- [chain_prepared::desk::shelf::when]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.when (test : Bool) (j : Std.U16) : Result Std.U128 := do
  if test
  then board.only j
  else ok 0#u128

/-- [chain_prepared::desk::shelf::due]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.due_loop.body
  (round : Std.U16)
  (closed : alloc.collections.vec_deque.VecDeque (Std.U16 × (alloc.sync.Arc
  (alloc.vec.Vec (Option board.Place)))) Global) :
  Result (ControlFlow (alloc.collections.vec_deque.VecDeque (Std.U16 ×
    (alloc.sync.Arc (alloc.vec.Vec (Option board.Place)))) Global)
    (alloc.collections.vec_deque.VecDeque (Std.U16 × (alloc.sync.Arc
    (alloc.vec.Vec (Option board.Place)))) Global))
  := do
  let b ← alloc.collections.vec_deque.VecDeque.is_empty closed
  if b
  then ok (done closed)
  else
    let (i, _) ←
      alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
        closed 0#usize
    if i < round
    then
      let (_, closed1) ← alloc.collections.vec_deque.VecDeque.pop_front closed
      ok (cont closed1)
    else ok (done closed)

/-- [chain_prepared::desk::shelf::due]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.due_loop
  (closed : alloc.collections.vec_deque.VecDeque (Std.U16 × (alloc.sync.Arc
  (alloc.vec.Vec (Option board.Place)))) Global) (round : Std.U16) :
  Result (alloc.collections.vec_deque.VecDeque (Std.U16 × (alloc.sync.Arc
    (alloc.vec.Vec (Option board.Place)))) Global)
  := do
  loop
    (fun closed1 => desk.shelf.due_loop.body round closed1)
    closed

/-- [chain_prepared::desk::shelf::due]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.due
  (closed : alloc.collections.vec_deque.VecDeque (Std.U16 × (alloc.sync.Arc
  (alloc.vec.Vec (Option board.Place)))) Global) (round : Std.U16) :
  Result ((Option (Std.U16 × (alloc.sync.Arc (alloc.vec.Vec (Option
    board.Place))))) × (alloc.collections.vec_deque.VecDeque (Std.U16 ×
    (alloc.sync.Arc (alloc.vec.Vec (Option board.Place)))) Global))
  := do
  let closed1 ← desk.shelf.due_loop closed round
  let b ← alloc.collections.vec_deque.VecDeque.is_empty closed1
  if b
  then ok (none, closed1)
  else
    let (i, _) ←
      alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
        closed1 0#usize
    let (_, a) ←
      alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
        closed1 0#usize
    let a1 ←
      alloc.sync.Arc.Insts.CoreCloneClone.clone
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
    ok (some (i, a1), closed1)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::new]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.new
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) :
  Result (desk.shelf.Shelf P)
  := do
  let pieces ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U8 × (Array Std.U8
      48#usize)) desk.shelf.Piece
  let «open» ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U8 × (Array Std.U8
      48#usize)) (Std.U128 × Std.U16)
  let bundles ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U16 × (Std.U16 ×
      (Array Std.U8 48#usize))) (Option Bool)
  let vd ←
    alloc.collections.vec_deque.VecDequeTGlobal.new ((Array Std.U8 48#usize) ×
      (alloc.sync.Arc (alloc.vec.Vec P)))
  let s ← streams.Streams.new corecloneCloneInst corecmpOrdInst
  ok { pieces, «open», voted := vd, bundles, turn := 0#u64, streams := s }

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.grant
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (readers : Std.U128)
  (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  let (all, last) ←
    streams.get_or (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) (BuiltinCopy (Std.U128
      × Std.U16)) self.open «name» (0#u128, round)
  let i ← lift (all ||| readers)
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 last round
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) self.open «name» (i, i1)
  if round > last
  then
    let s ←
      streams.Streams.renew corecloneCloneInst corecmpOrdInst self.streams
        «name»
    ok { self with «open» := bm, streams := s }
  else ok { self with «open» := bm }

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::aged]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.aged_loop.body
  (round : Option Std.U64) (epoch : Std.U64)
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  desk.shelf.Piece) (gone : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) desk.shelf.Piece) × (alloc.vec.Vec (Std.U8 × (Array
    Std.U8 48#usize)))) (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done gone)
  | some p =>
    let ((i, a), piece) := p
    let b ← desk.shelf.stays i piece.at round epoch
    if b
    then ok (cont (iter1, gone))
    else let gone1 ← alloc.vec.Vec.push gone (i, a)
         ok (cont (iter1, gone1))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::aged]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.aged_loop
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  desk.shelf.Piece) (round : Option Std.U64) (epoch : Std.U64)
  (gone : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  := do
  loop
    (fun (iter1, gone1) => desk.shelf.Shelf.aged_loop.body round epoch iter1
      gone1)
    (iter, gone)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::aged]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.aged
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (round : Option Std.U64)
  (epoch : Std.U64) :
  Result (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.pieces
  desk.shelf.Shelf.aged_loop iter round epoch (alloc.vec.Vec.new (Std.U8 ×
    (Array Std.U8 48#usize)))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::closed]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.closed_loop.body
  (bm : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
  desk.shelf.Piece Global)
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  (Std.U128 × Std.U16))
  (gone : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) (Std.U128 × Std.U16)) × (alloc.vec.Vec (Std.U8 × (Array
    Std.U8 48#usize)))) (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))))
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
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U8 ×
        (Array Std.U8 48#usize))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) bm (i2, a)
    if b
    then ok (cont (iter1, gone))
    else let gone1 ← alloc.vec.Vec.push gone (i, a)
         ok (cont (iter1, gone1))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::closed]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.closed_loop
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  (Std.U128 × Std.U16))
  (bm : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
  desk.shelf.Piece Global)
  (gone : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  := do
  loop
    (fun (iter1, gone1) => desk.shelf.Shelf.closed_loop.body bm iter1 gone1)
    (iter, gone)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::closed]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.closed
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) :
  Result (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.open
  desk.shelf.Shelf.closed_loop iter self.pieces (alloc.vec.Vec.new (Std.U8 ×
    (Array Std.U8 48#usize)))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{impl core::ops::function::Fn<((u8, [u8; 48usize]),), bool> for chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{closure}<'_0, P>}::call]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnTuplePairU8ArrayU848Bool.call
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (c : desk.shelf.Shelf.forget.closure P)
  (tupled_args : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  alloc.collections.btree.map.BTreeMap.contains_key core.core.clone.CloneGlobal
    (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
    (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
    core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
    (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) c tupled_args

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{impl core::ops::function::FnMut<((u8, [u8; 48usize]),), bool> for chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{closure}<'_0, P>}::call_mut]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnMutTuplePairU8ArrayU848Bool.call_mut
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (state : desk.shelf.Shelf.forget.closure P)
  (args : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (Bool × (desk.shelf.Shelf.forget.closure P))
  := do
  let b ←
    desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnTuplePairU8ArrayU848Bool.call
      corecloneCloneInst corecmpOrdInst state args
  ok (b, state)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{impl core::ops::function::FnOnce<((u8, [u8; 48usize]),), bool> for chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{closure}<'_0, P>}::call_once]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnOnceTuplePairU8ArrayU848Bool.call_once
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (c : desk.shelf.Shelf.forget.closure P)
  (p : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Bool
  := do
  let (b, _) ←
    desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnMutTuplePairU8ArrayU848Bool.call_mut
      corecloneCloneInst corecmpOrdInst c p
  ok b

/-- Trait implementation: [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{impl core::ops::function::FnOnce<((u8, [u8; 48usize]),), bool> for chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{closure}<'_0, P>}]
    Source: 'prepared/src/desk/shelf.rs' -/
@[reducible]
def _root_.chain_prepared.desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnOnceTuplePairU8ArrayU848Bool
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) : core.ops.function.FnOnce (desk.shelf.Shelf.forget.closure
  P) (Std.U8 × (Array Std.U8 48#usize)) Bool := {
  call_once :=
    desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnOnceTuplePairU8ArrayU848Bool.call_once
    corecloneCloneInst corecmpOrdInst
}

/-- Trait implementation: [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{impl core::ops::function::FnMut<((u8, [u8; 48usize]),), bool> for chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{closure}<'_0, P>}]
    Source: 'prepared/src/desk/shelf.rs' -/
@[reducible]
def _root_.chain_prepared.desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnMutTuplePairU8ArrayU848Bool
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) : core.ops.function.FnMut (desk.shelf.Shelf.forget.closure P)
  (Std.U8 × (Array Std.U8 48#usize)) Bool := {
  FnOnceInst :=
    desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnOnceTuplePairU8ArrayU848Bool
    corecloneCloneInst corecmpOrdInst
  call_mut :=
    desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnMutTuplePairU8ArrayU848Bool.call_mut
    corecloneCloneInst corecmpOrdInst
}

/-- Trait implementation: [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{impl core::ops::function::Fn<((u8, [u8; 48usize]),), bool> for chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{closure}<'_0, P>}]
    Source: 'prepared/src/desk/shelf.rs' -/
@[reducible]
def _root_.chain_prepared.desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnTuplePairU8ArrayU848Bool
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) : core.ops.function.Fn (desk.shelf.Shelf.forget.closure P)
  (Std.U8 × (Array Std.U8 48#usize)) Bool := {
  FnMutInst :=
    desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnMutTuplePairU8ArrayU848Bool
    corecloneCloneInst corecmpOrdInst
  call :=
    desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnTuplePairU8ArrayU848Bool.call
    corecloneCloneInst corecmpOrdInst
}

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.forget
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (round : Option Std.U64)
  (epoch : Std.U64) :
  Result (desk.shelf.Shelf P)
  := do
  let aged ←
    desk.shelf.Shelf.aged corecloneCloneInst corecmpOrdInst self round epoch
  let s := alloc.vec.Vec.deref aged
  let pieces ←
    streams.remove_all (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.pieces s
  let closed ←
    desk.shelf.Shelf.closed corecloneCloneInst corecmpOrdInst
      { self with pieces }
  let s1 := alloc.vec.Vec.deref closed
  let bm ←
    streams.remove_all (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.open s1
  let s2 ←
    streams.Streams.forget corecloneCloneInst corecmpOrdInst
      (desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnTuplePairU8ArrayU848Bool
      corecloneCloneInst corecmpOrdInst) self.streams pieces
  ok { self with pieces, «open» := bm, streams := s2 }

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::turn_over]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.turn_over
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) :
  Result (desk.shelf.Shelf P)
  := do
  let bm ←
    alloc.collections.btree.map.BTreeMap.clear core.core.clone.CloneGlobal
      self.bundles
  let i ← self.turn + 1#u64
  ok { self with bundles := bm, turn := i }

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::close]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.close
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (epoch : Std.U64) :
  Result (desk.shelf.Shelf P)
  := do
  let self1 ←
    desk.shelf.Shelf.forget corecloneCloneInst corecmpOrdInst self none epoch
  desk.shelf.Shelf.turn_over corecloneCloneInst corecmpOrdInst self1

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::renew]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.renew
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) («at» : Std.U64) :
  Result (Bool × (desk.shelf.Shelf P))
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.pieces «name»
  match o with
  | none => let bm := get_mut_back none
            ok (false, { self with pieces := bm })
  | some piece =>
    let i ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 piece.at «at»
    let bm := get_mut_back (some { piece with «at» := i })
    ok (true, { self with pieces := bm })

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::put]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.put
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (bytes1 : bytes.bytes.Bytes)
  («at» : Std.U64) :
  Result (desk.shelf.Shelf P)
  := do
  let (b, self1) ←
    desk.shelf.Shelf.renew corecloneCloneInst corecmpOrdInst self «name» «at»
  if b
  then ok self1
  else
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) self1.pieces «name»
        ({ data := bytes1, «at», fragment := none } : desk.shelf.Piece)
    ok { self1 with pieces := bm }

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::vote]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.vote
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  (voters : alloc.sync.Arc (alloc.vec.Vec P)) (height : Std.U64)
  (digest : Array Std.U8 48#usize) (bytes1 : bytes.bytes.Bytes) :
  Result (desk.shelf.Shelf P)
  := do
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) self.pieces (streams.BLOCK, digest)
      ({ data := bytes1, «at» := height, fragment := none } : desk.shelf.Piece)
  let b := core.option.Option.is_none o
  let vd ←
    if b
    then
      alloc.collections.vec_deque.VecDeque.push_back self.voted (digest,
        voters)
    else ok self.voted
  let i ← alloc.collections.vec_deque.VecDeque.len vd
  if i > desk.RECENT
  then
    let (o1, vd1) ← alloc.collections.vec_deque.VecDeque.pop_front vd
    match o1 with
    | none => ok { self with pieces := bm, voted := vd1 }
    | some p =>
      let (old, _) := p
      let (_, bm1) ←
        alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
          (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd
          48#usize core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
          (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) bm (streams.BLOCK,
          old)
      let i1 ← lift (streams.BLOCK ||| streams.SHARD)
      let s ←
        streams.Streams.renew corecloneCloneInst corecmpOrdInst self.streams
          (i1, old)
      ok { self with pieces := bm1, voted := vd1, streams := s }
  else ok { self with pieces := bm, voted := vd }

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::count]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.count
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (post : board.Post) (me : Std.U16) (round : Std.U64) :
  Result (desk.shelf.Shelf P)
  := do
  let (_, self1) ←
    desk.shelf.Shelf.renew corecloneCloneInst corecmpOrdInst self
      (streams.HEAD, post.digest) round
  let o ←
    desk.shelf.Shelf.head corecloneCloneInst corecmpOrdInst self1 setup post
  match o with
  | none => ok self1
  | some signed =>
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref signed
    let o1 ← posts.part s me
    match o1 with
    | none => ok self1
    | some digest =>
      let (_, self2) ←
        desk.shelf.Shelf.renew corecloneCloneInst corecmpOrdInst self1
          (streams.PART, digest) round
      ok self2

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::count_all]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.count_all_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (setup : varve.setup.Setup)
  (counted : Slice (Option board.Place)) (me : Std.U16) (round : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (self : desk.shelf.Shelf P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.shelf.Shelf P))
    (desk.shelf.Shelf P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let o1 ← Slice.index_usize counted i
    match o1 with
    | none => ok (cont (iter1, self))
    | some «at» =>
      let i1 ← lift (core.convert.num.FromU64U16.from round)
      let self1 ←
        desk.shelf.Shelf.count corecloneCloneInst corecmpOrdInst self setup
          «at».post me i1
      ok (cont (iter1, self1))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::count_all]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.count_all_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (counted : Slice (Option board.Place)) (me : Std.U16) (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  loop
    (fun (iter1, self1) => desk.shelf.Shelf.count_all_loop.body
      corecloneCloneInst corecmpOrdInst setup counted me round iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::count_all]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.count_all
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (counted : Slice (Option board.Place)) (me : Std.U16) (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  let i := Slice.len counted
  desk.shelf.Shelf.count_all_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i } self setup counted me round

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_heads]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.grant_heads_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (standing : Slice (Option board.Place))
  (participants : Std.U128) (round : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (self : desk.shelf.Shelf P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.shelf.Shelf P))
    (desk.shelf.Shelf P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let o1 ← Slice.index_usize standing i
    match o1 with
    | none => ok (cont (iter1, self))
    | some «at» =>
      let i1 ← lift (streams.HEAD ||| streams.SHARD)
      let i2 ← lift (~~~ «at».heads)
      let i3 ← lift (participants &&& i2)
      let self1 ←
        desk.shelf.Shelf.grant corecloneCloneInst corecmpOrdInst self (i1,
          «at».post.digest) i3 round
      ok (cont (iter1, self1))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_heads]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.grant_heads_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.shelf.Shelf P) (standing : Slice (Option board.Place))
  (participants : Std.U128) (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  loop
    (fun (iter1, self1) => desk.shelf.Shelf.grant_heads_loop.body
      corecloneCloneInst corecmpOrdInst standing participants round iter1
      self1)
    (iter, self)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_heads]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.grant_heads
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  (standing : Slice (Option board.Place)) (participants : Std.U128)
  (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  let i := Slice.len standing
  desk.shelf.Shelf.grant_heads_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i } self standing participants round

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_part]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.grant_part
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (signed : Slice Std.U8)
  (reader : Std.U16) (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  let o ← posts.part signed reader
  match o with
  | none => ok self
  | some digest =>
    let i ← lift (streams.PART ||| streams.SHARD)
    let i1 ← board.only reader
    desk.shelf.Shelf.grant corecloneCloneInst corecmpOrdInst self (i, digest)
      i1 round

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_parts]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.grant_parts_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (signed : Slice Std.U8) (owed : Std.U128) (round : Std.U16)
  (iter : core.ops.range.Range Std.U16) (self : desk.shelf.Shelf P) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (desk.shelf.Shelf P))
    (desk.shelf.Shelf P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done self)
  | some reader =>
    let i ← board.only reader
    let i1 ← lift (owed &&& i)
    if i1 != 0#u128
    then
      let self1 ←
        desk.shelf.Shelf.grant_part corecloneCloneInst corecmpOrdInst self
          signed reader round
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_parts]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.grant_parts_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.U16)
  (self : desk.shelf.Shelf P) (signed : Slice Std.U8) (owed : Std.U128)
  (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  loop
    (fun (iter1, self1) => desk.shelf.Shelf.grant_parts_loop.body
      corecloneCloneInst corecmpOrdInst signed owed round iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_parts]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.grant_parts
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (signed : Slice Std.U8)
  (owed : Std.U128) (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  let i ← lift (UScalar.cast .U16 varve.setup.MAX_PARTIES)
  let i1 ← i + 1#u16
  desk.shelf.Shelf.grant_parts_loop corecloneCloneInst corecmpOrdInst
    { start := 1#u16, «end» := i1 } self signed owed round

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_counted]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.grant_counted
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  («at» : board.Place) (participants : Std.U128) (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  let i ← lift (streams.HEAD ||| streams.SHARD)
  let i1 ← lift (~~~ «at».heads)
  let i2 ← lift (participants &&& i1)
  let self1 ←
    desk.shelf.Shelf.grant corecloneCloneInst corecmpOrdInst self (i,
      «at».post.digest) i2 round
  let o ←
    desk.shelf.Shelf.head corecloneCloneInst corecmpOrdInst self1 setup
      «at».post
  match o with
  | none => ok self1
  | some signed =>
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref signed
    desk.shelf.Shelf.grant_parts corecloneCloneInst corecmpOrdInst self1 s
      «at».owed round

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_all]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.grant_all_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (setup : varve.setup.Setup)
  (counted : Slice (Option board.Place)) (participants : Std.U128)
  (round : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (self : desk.shelf.Shelf P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.shelf.Shelf P))
    (desk.shelf.Shelf P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let o1 ← Slice.index_usize counted i
    match o1 with
    | none => ok (cont (iter1, self))
    | some «at» =>
      let self1 ←
        desk.shelf.Shelf.grant_counted corecloneCloneInst corecmpOrdInst self
          setup «at» participants round
      ok (cont (iter1, self1))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_all]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.grant_all_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (counted : Slice (Option board.Place)) (participants : Std.U128)
  (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  loop
    (fun (iter1, self1) => desk.shelf.Shelf.grant_all_loop.body
      corecloneCloneInst corecmpOrdInst setup counted participants round iter1
      self1)
    (iter, self)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::grant_all]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.grant_all
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (counted : Slice (Option board.Place)) (participants : Std.U128)
  (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  let i := Slice.len counted
  desk.shelf.Shelf.grant_all_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i } self setup counted participants round

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::finalized]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.finalized
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (session : board.Session)
  (height : Std.U64) (me : Std.U16) (working : Option Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  let setup ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global session.setup
  let self1 ←
    match session.closed with
    | none => ok self
    | some counted =>
      do
      let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global counted
      let s := alloc.vec.Vec.deref v
      let i ← session.round - 1#u16
      desk.shelf.Shelf.count_all corecloneCloneInst corecmpOrdInst self setup s
        me i
  let self2 ←
    if session.since = height
    then
      do
      let b ←
        board.Stage.Insts.CoreCmpPartialEqStage.eq session.stage
          board.Stage.Posts
      if b
      then
        let oldest ← lift (core.num.U16.saturating_sub session.round 2#u16)
        let needed ←
          match working with
          | none => ok oldest
          | some round =>
            core.cmp.Ord.min.trait_default core.cmp.OrdU16 oldest round
        let i ← lift (core.convert.num.FromU64U16.from needed)
        let self3 ←
          desk.shelf.Shelf.forget corecloneCloneInst corecmpOrdInst self1 (some
            i) 0#u64
        desk.shelf.Shelf.turn_over corecloneCloneInst corecmpOrdInst self3
      else ok self1
    else ok self1
  let b ← desk.shelf.stand session.stage
  let self3 ←
    if b
    then
      let s := alloc.vec.Vec.deref session.posts
      desk.shelf.Shelf.grant_heads corecloneCloneInst corecmpOrdInst self2 s
        session.participants session.round
    else ok self2
  match session.closed with
  | none => ok self3
  | some counted =>
    let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global counted
    let s := alloc.vec.Vec.deref v
    let i ← session.round - 1#u16
    desk.shelf.Shelf.grant_all corecloneCloneInst corecmpOrdInst self3 setup s
      session.participants i

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::bundle]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.bundle
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (p : (Std.U16 × Std.U16)) («at» : board.Place)
  (jobs : alloc.vec.Vec desk.shelf.Unbundle) :
  Result ((Option Bool) × (desk.shelf.Shelf P) × (alloc.vec.Vec
    desk.shelf.Unbundle))
  := do
  let (round, sender) := p
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch «at».show
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (size, digest) := val
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U16 ×
        (Std.U16 × (Array Std.U8 48#usize)))) (Pair.Insts.CoreCmpOrd
        core.cmp.OrdU16 (Pair.Insts.CoreCmpOrd core.cmp.OrdU16
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU16 (Pair.Insts.CoreCmpOrd
        core.cmp.OrdU16 (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)))
        self.bundles (round, (sender, digest))
    if b
    then
      let o ←
        streams.get_or (Pair.Insts.CoreCmpOrd core.cmp.OrdU16
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU16 (Array.Insts.CoreCmpOrd
          48#usize core.cmp.OrdU8))) (core.option.Option.Insts.CoreMarkerCopy
          core.core.marker.CopyBool) self.bundles (round, (sender, digest))
          none
      ok (o, self, jobs)
    else
      let o ←
        desk.shelf.Shelf.head corecloneCloneInst corecmpOrdInst self setup
          «at».post
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let o1 ←
          desk.shelf.Shelf.data corecloneCloneInst corecmpOrdInst self
            (streams.BUNDLE, digest)
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (_, bm) ←
            alloc.collections.btree.map.BTreeMap.insert
              core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd
              core.cmp.OrdU16 (Pair.Insts.CoreCmpOrd core.cmp.OrdU16
              (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))) self.bundles
              (round, (sender, digest)) none
          let most ← board.max_part setup «at».post.step
          let jobs1 ←
            alloc.vec.Vec.push jobs
              ({
                 key := (round, (sender, digest)),
                 turn := self.turn,
                 bundle := val2,
                 signed := val1,
                 owed := «at».owed,
                 most,
                 size
               } : desk.shelf.Unbundle)
          ok (none, { self with bundles := bm }, jobs1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o2 ←
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              Bool residual
          ok (o2, self, jobs)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            Bool residual
        ok (o1, self, jobs)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Bool residual
    ok (o, self, jobs)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::put_parts]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.put_parts_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (round : Std.U16)
  (iter : alloc.vec.into_iter.IntoIter ((Array Std.U8 48#usize) ×
  bytes.bytes.Bytes)) (self : desk.shelf.Shelf P) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter ((Array Std.U8 48#usize) ×
    bytes.bytes.Bytes)) × (desk.shelf.Shelf P)) (desk.shelf.Shelf P))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done self)
  | some p =>
    let (digest, part) := p
    let i ← lift (core.convert.num.FromU64U16.from round)
    let self1 ←
      desk.shelf.Shelf.put corecloneCloneInst corecmpOrdInst self
        (streams.PART, digest) part i
    ok (cont (iter1, self1))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::put_parts]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.put_parts_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P)
  (iter : alloc.vec.into_iter.IntoIter ((Array Std.U8 48#usize) ×
  bytes.bytes.Bytes)) (self : desk.shelf.Shelf P) (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  loop
    (fun (iter1, self1) => desk.shelf.Shelf.put_parts_loop.body
      corecloneCloneInst corecmpOrdInst round iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::put_parts]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.put_parts
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  (parts1 : alloc.vec.Vec ((Array Std.U8 48#usize) × bytes.bytes.Bytes))
  (round : Std.U16) :
  Result (desk.shelf.Shelf P)
  := do
  let iter ← alloc.vec.IntoIteratorVec.into_iter parts1
  desk.shelf.Shelf.put_parts_loop corecloneCloneInst corecmpOrdInst iter self
    round

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::unbundled]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.unbundled
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P)
  (key : (Std.U16 × (Std.U16 × (Array Std.U8 48#usize)))) (turn : Std.U64)
  (parts1 : Option (alloc.vec.Vec ((Array Std.U8 48#usize) ×
  bytes.bytes.Bytes))) :
  Result (Bool × (desk.shelf.Shelf P))
  := do
  if turn != self.turn
  then ok (false, self)
  else
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U16 ×
        (Std.U16 × (Array Std.U8 48#usize)))) (Pair.Insts.CoreCmpOrd
        core.cmp.OrdU16 (Pair.Insts.CoreCmpOrd core.cmp.OrdU16
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU16 (Pair.Insts.CoreCmpOrd
        core.cmp.OrdU16 (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)))
        self.bundles key
    if b
    then
      let b1 := core.option.Option.is_some parts1
      let (_, bm) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU16 (Pair.Insts.CoreCmpOrd
          core.cmp.OrdU16 (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)))
          self.bundles key (some b1)
      match parts1 with
      | none => ok (true, { self with bundles := bm })
      | some parts2 =>
        let (i, _) := key
        let self1 ←
          desk.shelf.Shelf.put_parts corecloneCloneInst corecmpOrdInst
            { self with bundles := bm } parts2 i
        ok (true, self1)
    else ok (false, self)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::has]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.has
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (post : board.Post) (me : Std.U16) :
  Result (Bool × Bool × Bool)
  := do
  let o ←
    desk.shelf.Shelf.head corecloneCloneInst corecmpOrdInst self setup post
  let head := core.option.Option.is_some o
  let r ←
    desk.shelf.Shelf.part corecloneCloneInst corecmpOrdInst self setup post me
  match r with
  | core.result.Result.Ok _ => ok (head, true, false)
  | core.result.Result.Err missing =>
    let b := core.option.Option.is_some missing
    ok (head, false, b)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::heads]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.heads_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (posts1 : Slice (Option board.Place)) (me : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (heads : Std.U128)
  (parts1 : Std.U128) (waits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 × Std.U128 ×
    Bool) (Std.U128 × Std.U128 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (heads, parts1, waits))
  | some i =>
    let o1 ← Slice.index_usize posts1 i
    match o1 with
    | none => ok (cont (iter1, heads, parts1, waits))
    | some «at» =>
      let (head, part, missing) ←
        desk.shelf.Shelf.has corecloneCloneInst corecmpOrdInst self setup
          «at».post me
      let i1 ← lift (UScalar.cast .U16 i)
      let i2 ← i1 + 1#u16
      let i3 ← desk.shelf.when head i2
      let heads1 ← lift (heads ||| i3)
      let i4 ← lift (UScalar.cast .U16 i)
      let i5 ← i4 + 1#u16
      let i6 ← desk.shelf.when part i5
      let parts2 ← lift (parts1 ||| i6)
      if waits
      then ok (cont (iter1, heads1, parts2, true))
      else ok (cont (iter1, heads1, parts2, missing))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::heads]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.heads_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (posts1 : Slice (Option board.Place)) (me : Std.U16) (heads : Std.U128)
  (parts1 : Std.U128) (waits : Bool) :
  Result (Std.U128 × Std.U128 × Bool)
  := do
  loop
    (fun (iter1, heads1, parts2, waits1) => desk.shelf.Shelf.heads_loop.body
      corecloneCloneInst corecmpOrdInst self setup posts1 me iter1 heads1
      parts2 waits1)
    (iter, heads, parts1, waits)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::heads]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.heads
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (posts1 : Slice (Option board.Place)) (me : Std.U16) :
  Result (Std.U128 × Std.U128 × Bool)
  := do
  let i := Slice.len posts1
  desk.shelf.Shelf.heads_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i } self setup posts1 me 0#u128 0#u128 false

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::shown]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.shown
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (key : (Std.U16 × Std.U16)) («at» : Option board.Place)
  (jobs : alloc.vec.Vec desk.shelf.Unbundle) :
  Result ((Bool × Bool) × (desk.shelf.Shelf P) × (alloc.vec.Vec
    desk.shelf.Unbundle))
  := do
  match «at» with
  | none => ok ((false, false), self, jobs)
  | some at1 =>
    let b := core.option.Option.is_some at1.show
    if b
    then
      let (o, self1, jobs1) ←
        desk.shelf.Shelf.bundle corecloneCloneInst corecmpOrdInst self setup
          key at1 jobs
      match o with
      | none => ok ((false, true), self1, jobs1)
      | some valid => ok ((valid, false), self1, jobs1)
    else ok ((false, false), self, jobs)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::shows]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.shows_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (setup : varve.setup.Setup)
  (posts1 : Slice (Option board.Place)) (round : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (self : desk.shelf.Shelf P)
  (jobs : alloc.vec.Vec desk.shelf.Unbundle) (bundles : Std.U128)
  (waits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.shelf.Shelf P)
    × (alloc.vec.Vec desk.shelf.Unbundle) × Std.U128 × Bool) ((desk.shelf.Shelf
    P) × (alloc.vec.Vec desk.shelf.Unbundle) × Std.U128 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, jobs, bundles, waits))
  | some i =>
    let i1 ← lift (UScalar.cast .U16 i)
    let i2 ← i1 + 1#u16
    let o1 ← Slice.index_usize posts1 i
    let ((valid, missing), self1, jobs1) ←
      desk.shelf.Shelf.shown corecloneCloneInst corecmpOrdInst self setup
        (round, i2) o1 jobs
    let i3 ← lift (UScalar.cast .U16 i)
    let i4 ← i3 + 1#u16
    let i5 ← desk.shelf.when valid i4
    let bundles1 ← lift (bundles ||| i5)
    if waits
    then ok (cont (iter1, self1, jobs1, bundles1, true))
    else ok (cont (iter1, self1, jobs1, bundles1, missing))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::shows]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.shows_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (posts1 : Slice (Option board.Place)) (round : Std.U16)
  (jobs : alloc.vec.Vec desk.shelf.Unbundle) (bundles : Std.U128)
  (waits : Bool) :
  Result ((desk.shelf.Shelf P) × (alloc.vec.Vec desk.shelf.Unbundle) × Std.U128
    × Bool)
  := do
  loop
    (fun (iter1, self1, jobs1, bundles1, waits1) =>
      desk.shelf.Shelf.shows_loop.body corecloneCloneInst corecmpOrdInst setup
      posts1 round iter1 self1 jobs1 bundles1 waits1)
    (iter, self, jobs, bundles, waits)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::shows]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.shows
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (posts1 : Slice (Option board.Place)) (round : Std.U16)
  (jobs : alloc.vec.Vec desk.shelf.Unbundle) :
  Result ((Std.U128 × Bool) × (desk.shelf.Shelf P) × (alloc.vec.Vec
    desk.shelf.Unbundle))
  := do
  let i := Slice.len posts1
  let (self1, jobs1, bundles, waits) ←
    desk.shelf.Shelf.shows_loop corecloneCloneInst corecmpOrdInst
      { start := 0#usize, «end» := i } self setup posts1 round jobs 0#u128
      false
  ok ((bundles, waits), self1, jobs1)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::owed]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.owed_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  («at» : board.Place) (iter : core.ops.range.Range Std.U16)
  (parts1 : alloc.vec.Vec bytes.bytes.Bytes) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    bytes.bytes.Bytes) × Bool) ((alloc.vec.Vec bytes.bytes.Bytes) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (parts1, whole))
  | some reader =>
    if whole
    then
      let i ← board.only reader
      let i1 ← lift («at».owed &&& i)
      if i1 != 0#u128
      then
        let r ←
          desk.shelf.Shelf.part corecloneCloneInst corecmpOrdInst self setup
            «at».post reader
        match r with
        | core.result.Result.Ok part =>
          let parts2 ← alloc.vec.Vec.push parts1 part
          ok (cont (iter1, parts2, true))
        | core.result.Result.Err _ => ok (cont (iter1, parts1, false))
      else ok (cont (iter1, parts1, true))
    else ok (cont (iter1, parts1, false))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::owed]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.owed_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.U16)
  (self : desk.shelf.Shelf P) (setup : varve.setup.Setup) («at» : board.Place)
  (parts1 : alloc.vec.Vec bytes.bytes.Bytes) (whole : Bool) :
  Result ((alloc.vec.Vec bytes.bytes.Bytes) × Bool)
  := do
  loop
    (fun (iter1, parts2, whole1) => desk.shelf.Shelf.owed_loop.body
      corecloneCloneInst corecmpOrdInst self setup «at» iter1 parts2 whole1)
    (iter, parts1, whole)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::owed]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.owed
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  («at» : board.Place) :
  Result (Option (alloc.vec.Vec bytes.bytes.Bytes))
  := do
  let i ← lift (UScalar.cast .U16 varve.setup.MAX_PARTIES)
  let i1 ← i + 1#u16
  let (parts1, whole) ←
    desk.shelf.Shelf.owed_loop corecloneCloneInst corecmpOrdInst
      { start := 1#u16, «end» := i1 } self setup «at» (alloc.vec.Vec.new
      bytes.bytes.Bytes) true
  if whole
  then ok (some parts1)
  else ok none

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::show]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.show
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (session : board.Session)
  (me : Std.U16) :
  Result desk.shelf.Reply
  := do
  let o ← board.Session.post session me
  match o with
  | none => ok desk.shelf.Reply.Nothing
  | some «at» =>
    if «at».owed = 0#u128
    then ok desk.shelf.Reply.Nothing
    else
      let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global session.setup
      let o1 ←
        desk.shelf.Shelf.owed corecloneCloneInst corecmpOrdInst self s «at»
      match o1 with
      | none => ok desk.shelf.Reply.Nothing
      | some parts1 => ok (desk.shelf.Reply.Show «at».post parts1)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::reply]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.reply
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (session : board.Session)
  (me : Std.U16) :
  Result ((desk.shelf.Reply × (alloc.vec.Vec desk.shelf.Unbundle)) ×
    (desk.shelf.Shelf P))
  := do
  let setup ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global session.setup
  let b ← board.Session.listed session me
  if b
  then
    let b1 ← board.Session.done session
    if b1
    then
      ok ((desk.shelf.Reply.Nothing, alloc.vec.Vec.new desk.shelf.Unbundle),
        self)
    else
      let signature ← bytes.bytes.Bytes.new
      match session.stage with
      | board.Stage.Posts =>
        ok ((desk.shelf.Reply.Nothing, alloc.vec.Vec.new desk.shelf.Unbundle),
          self)
      | board.Stage.Heads =>
        let s := alloc.vec.Vec.deref session.posts
        let (heads, parts1, waits) ←
          desk.shelf.Shelf.heads corecloneCloneInst corecmpOrdInst self setup s
            me
        let i ← board.Session.bound session
        let parts2 ← lift (parts1 &&& i)
        ok ((desk.shelf.Reply.Receipt (board.Entry.Heads session.round me heads
          parts2 signature) waits, alloc.vec.Vec.new desk.shelf.Unbundle),
          self)
      | board.Stage.Shows =>
        let reply ←
          desk.shelf.Shelf.show corecloneCloneInst corecmpOrdInst self session
            me
        ok ((reply, alloc.vec.Vec.new desk.shelf.Unbundle), self)
      | board.Stage.Bundles =>
        let s := alloc.vec.Vec.deref session.posts
        let ((bundles, waits), self1, jobs) ←
          desk.shelf.Shelf.shows corecloneCloneInst corecmpOrdInst self setup s
            session.round (alloc.vec.Vec.new desk.shelf.Unbundle)
        ok ((desk.shelf.Reply.Receipt (board.Entry.Bundles session.round me
          bundles signature) waits, jobs), self1)
  else
    ok ((desk.shelf.Reply.Nothing, alloc.vec.Vec.new desk.shelf.Unbundle),
      self)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::counted]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.counted
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  («at» : board.Place) (reader : Std.U16) :
  Result (Option (bytes.bytes.Bytes × bytes.bytes.Bytes))
  := do
  let o ←
    desk.shelf.Shelf.head corecloneCloneInst corecmpOrdInst self setup
      «at».post
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r ←
      desk.shelf.Shelf.part corecloneCloneInst corecmpOrdInst self setup
        «at».post reader
    match r with
    | core.result.Result.Ok part => ok (some (val, part))
    | core.result.Result.Err _ =>
      let i ← board.only reader
      let i1 ← lift («at».owed &&& i)
      if i1 = 0#u128
      then let b ← bytes.bytes.Bytes.new
           ok (some (val, b))
      else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (bytes.bytes.Bytes × bytes.bytes.Bytes) residual

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::deliver]: loop body 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.shelf.Shelf.deliver_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (counted : Slice (Option board.Place)) (reader : Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes))
  (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes)) × Bool) ((alloc.vec.Vec
    (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, whole))
  | some i =>
    if whole
    then
      let o1 ← Slice.index_usize counted i
      match o1 with
      | none => ok (cont (iter1, held, true))
      | some «at» =>
        let o2 ←
          desk.shelf.Shelf.counted corecloneCloneInst corecmpOrdInst self setup
            «at» reader
        match o2 with
        | none => ok (cont (iter1, held, false))
        | some p =>
          let (signed, part) := p
          let i1 ← lift (UScalar.cast .U16 i)
          let i2 ← i1 + 1#u16
          let held1 ← alloc.vec.Vec.push held (i2, signed, part)
          ok (cont (iter1, held1, true))
    else ok (cont (iter1, held, false))

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::deliver]: loop 0:
    Source: 'prepared/src/desk/shelf.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.shelf.Shelf.deliver_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (counted : Slice (Option board.Place)) (reader : Std.U16)
  (held : alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes))
  (whole : Bool) :
  Result ((alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes)) ×
    Bool)
  := do
  loop
    (fun (iter1, held1, whole1) => desk.shelf.Shelf.deliver_loop.body
      corecloneCloneInst corecmpOrdInst self setup counted reader iter1 held1
      whole1)
    (iter, held, whole)

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::deliver]:
    Source: 'prepared/src/desk/shelf.rs' -/
def _root_.chain_prepared.desk.shelf.Shelf.deliver
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.shelf.Shelf P) (setup : varve.setup.Setup)
  (counted : Slice (Option board.Place)) (reader : Std.U16) (age : Std.U16) :
  Result desk.shelf.Delivery
  := do
  let i := Slice.len counted
  let (held, whole) ←
    desk.shelf.Shelf.deliver_loop corecloneCloneInst corecmpOrdInst
      { start := 0#usize, «end» := i } self setup counted reader
      (alloc.vec.Vec.new (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes))
      true
  if whole
  then ok (desk.shelf.Delivery.Due held)
  else
    if age > 2#u16
    then ok desk.shelf.Delivery.Lapsed
    else ok desk.shelf.Delivery.Waits

end chain_prepared
