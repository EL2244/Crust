-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
import Rust.ChainDesk.Funs.DeskHeard
import Rust.ChainDesk.Funs.DeskShelf
import Rust.ChainDesk.Funs.Streams
import Rust.Std.Extra.VecDeque
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::new]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.new
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize) (me : P)
  (fragment : F) :
  Result (desk.needs.Needs P F)
  := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (P × (Std.U8 × (Array
      Std.U8 48#usize))) (Std.U64 × Std.Usize)
  ok { me, fragment, wanted := bm }

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::one]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.one
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F) (peer : P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (order : Std.U64)
  (most : Std.Usize) :
  Result (desk.needs.Needs P F)
  := do
  let t ← corecloneCloneInst.clone peer
  let (i, i1) ←
    streams.get_or (Pair.Insts.CoreCmpOrd corecmpOrdInst (Pair.Insts.CoreCmpOrd
      core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)))
      (BuiltinCopy (Std.U64 × Std.Usize)) self.wanted (t, «name») (order, most)
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 i order
  let i3 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i1 most
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd corecmpOrdInst (Pair.Insts.CoreCmpOrd
      core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)))
      self.wanted (t, «name») (i2, i3)
  ok { self with wanted := bm }

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::want]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.want_loop.body
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize) (names : Slice P)
  («from» : Std.U128) («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (order : Std.U64) (most : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : desk.needs.Needs P F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.needs.Needs P
    F)) (desk.needs.Needs P F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← lift (UScalar.cast .U16 i)
    let i2 ← i1 + 1#u16
    let i3 ← board.only i2
    let i4 ← lift («from» &&& i3)
    if i4 != 0#u128
    then
      let t ← Slice.index_usize names i
      let b ← corecmpOrdInst.eqInst.partialEqInst.ne t self.me
      if b
      then
        let t1 ← Slice.index_usize names i
        let self1 ←
          desk.needs.Needs.one corecloneCloneInst corecmpOrdInst
            coreopsfunctionFnFPairUsizeUsizeUsizeInst self t1 «name» order most
        ok (cont (iter1, self1))
      else ok (cont (iter1, self))
    else ok (cont (iter1, self))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::want]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.want_loop
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F)
  (names : Slice P) («from» : Std.U128)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (order : Std.U64)
  (most : Std.Usize) :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.want_loop.body corecloneCloneInst
      corecmpOrdInst coreopsfunctionFnFPairUsizeUsizeUsizeInst names «from»
      «name» order most iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::want]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.want
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F) (names : Slice P) («from» : Std.U128)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (order : Std.U64)
  (most : Std.Usize) :
  Result (desk.needs.Needs P F)
  := do
  let i := Slice.len names
  let i1 ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize i varve.setup.MAX_PARTIES
  desk.needs.Needs.want_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst { start := 0#usize, «end» := i1 }
    self names «from» «name» order most

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::shards]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.shards
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F) (names : Slice P) («from» : Std.U128)
  (piece : (Std.U8 × (Array Std.U8 48#usize))) (order : Std.U64)
  (p : (Std.Usize × Std.Usize)) :
  Result (desk.needs.Needs P F)
  := do
  let most ← coreopsfunctionFnFPairUsizeUsizeUsizeInst.call self.fragment p
  let (i, a) := piece
  let i1 ← lift (i ||| streams.SHARD)
  desk.needs.Needs.want corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst self names «from» (i1, a) order
    most

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::root]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.root
  {P : Type} {F : Type} {U : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F) (shelf : desk.shelf.Shelf P)
  (p : (Std.U64 × (service.Coming P))) (ready : Bool)
  (read : alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize) U
  Global) :
  Result (desk.needs.Needs P F)
  := do
  let (epoch, coming) := p
  let setup ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global coming.setup
  let o ← if ready
          then ok coming.roots.keys
          else ok coming.roots.table
  match o with
  | none => ok self
  | some root =>
    let (kind, most) ←
      if ready
      then do
           let i ← posts.max_keys setup
           ok (streams.KEYS, i)
      else
        do
        let i ← board.max_stored setup coming.roots.size
        ok (streams.TABLE, i)
    let b ←
      desk.shelf.Shelf.holds corecloneCloneInst corecmpOrdInst shelf (kind,
        root)
    if b
    then ok self
    else
      let b1 ←
        alloc.collections.btree.map.BTreeMap.contains_key
          core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Array Std.U8
          48#usize)) (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)
          (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) read root
      if b1
      then ok self
      else
        let v ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global coming.names
        let s := alloc.vec.Vec.deref v
        desk.needs.Needs.shards corecloneCloneInst corecmpOrdInst
          coreopsfunctionFnFPairUsizeUsizeUsizeInst self s core.num.U128.MAX
          (kind, root) epoch (setup.n, most)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::roots]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.roots_loop.body
  {P : Type} {F : Type} {T : Type} {U : Type} (corecloneCloneInst :
  core.clone.Clone P) (corecmpOrdInst : core.cmp.Ord P)
  (coreopsfunctionFnFPairUsizeUsizeUsizeInst : core.ops.function.Fn F
  (Std.Usize × Std.Usize) Std.Usize) (shelf : desk.shelf.Shelf P)
  (ready : alloc.collections.btree.map.BTreeMap Std.U64 T Global)
  (read : alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize) U
  Global) (iter : alloc.collections.btree.map.Iter Std.U64 (service.Coming P))
  (self : desk.needs.Needs P F) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Std.U64
    (service.Coming P)) × (desk.needs.Needs P F)) (desk.needs.Needs P F))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done self)
  | some p =>
    let (epoch, _) := p
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U64)
        core.cmp.OrdU64 core.cmp.OrdU64 ready epoch
    let self1 ←
      desk.needs.Needs.root corecloneCloneInst corecmpOrdInst
        coreopsfunctionFnFPairUsizeUsizeUsizeInst self shelf p b read
    ok (cont (iter1, self1))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::roots]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.roots_loop
  {P : Type} {F : Type} {T : Type} {U : Type} (corecloneCloneInst :
  core.clone.Clone P) (corecmpOrdInst : core.cmp.Ord P)
  (coreopsfunctionFnFPairUsizeUsizeUsizeInst : core.ops.function.Fn F
  (Std.Usize × Std.Usize) Std.Usize)
  (iter : alloc.collections.btree.map.Iter Std.U64 (service.Coming P))
  (self : desk.needs.Needs P F) (shelf : desk.shelf.Shelf P)
  (ready : alloc.collections.btree.map.BTreeMap Std.U64 T Global)
  (read : alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize) U
  Global) :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.roots_loop.body corecloneCloneInst
      corecmpOrdInst coreopsfunctionFnFPairUsizeUsizeUsizeInst shelf ready read
      iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::roots]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.roots
  {P : Type} {F : Type} {T : Type} {U : Type} (corecloneCloneInst :
  core.clone.Clone P) (corecmpOrdInst : core.cmp.Ord P)
  (coreopsfunctionFnFPairUsizeUsizeUsizeInst : core.ops.function.Fn F
  (Std.Usize × Std.Usize) Std.Usize) (self : desk.needs.Needs P F)
  (shelf : desk.shelf.Shelf P) (chain : desk.Chain P)
  (ready : alloc.collections.btree.map.BTreeMap Std.U64 T Global)
  (read : alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize) U
  Global) :
  Result (desk.needs.Needs P F)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      chain.named
  desk.needs.Needs.roots_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst iter self shelf ready read

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::block]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.block_loop.body
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (voters : Slice P) (view : Std.U64) (digest : Array Std.U8 48#usize)
  (iter : alloc.collections.btree.map.Iter Std.U16 Std.U32)
  (self : desk.needs.Needs P F) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Std.U16 Std.U32) ×
    (desk.needs.Needs P F)) (desk.needs.Needs P F))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done self)
  | some p =>
    let (k, size) := p
    let i ← board.only k
    let i1 ← lift (~~~ view)
    let i2 := Slice.len voters
    let i3 ← lift (UScalar.cast .Usize size)
    let self1 ←
      desk.needs.Needs.shards corecloneCloneInst corecmpOrdInst
        coreopsfunctionFnFPairUsizeUsizeUsizeInst self voters i (streams.BLOCK,
        digest) i1 (i2, i3)
    ok (cont (iter1, self1))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::block]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.block_loop
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (iter : alloc.collections.btree.map.Iter Std.U16 Std.U32)
  (self : desk.needs.Needs P F) (voters : Slice P) (view : Std.U64)
  (digest : Array Std.U8 48#usize) :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.block_loop.body corecloneCloneInst
      corecmpOrdInst coreopsfunctionFnFPairUsizeUsizeUsizeInst voters view
      digest iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::block]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.block
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F) (voters : Slice P) (view : Std.U64)
  (digest : Array Std.U8 48#usize) (seen : desk.heard.Seen) :
  Result (desk.needs.Needs P F)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      seen.voters
  desk.needs.Needs.block_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst iter self voters view digest

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::blocks]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.blocks_loop.body
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (voters : Slice P)
  (iter : alloc.collections.btree.map.Iter (Std.U64 × (Std.U64 × (Array Std.U8
  48#usize))) desk.heard.Seen) (self : desk.needs.Needs P F) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U64 × (Std.U64 ×
    (Array Std.U8 48#usize))) desk.heard.Seen) × (desk.needs.Needs P F))
    (desk.needs.Needs P F))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done self)
  | some p =>
    let (key, seen) := p
    let b ← desk.heard.Seen.lacked seen
    if b
    then
      let (i, (_, a)) := key
      let self1 ←
        desk.needs.Needs.block corecloneCloneInst corecmpOrdInst
          coreopsfunctionFnFPairUsizeUsizeUsizeInst self voters i a seen
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::blocks]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.blocks_loop
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (iter : alloc.collections.btree.map.Iter (Std.U64 × (Std.U64 × (Array Std.U8
  48#usize))) desk.heard.Seen) (self : desk.needs.Needs P F) (voters : Slice P)
  :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.blocks_loop.body corecloneCloneInst
      corecmpOrdInst coreopsfunctionFnFPairUsizeUsizeUsizeInst voters iter1
      self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::blocks]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.blocks
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F) (chain : desk.Chain P)
  (heard : desk.heard.Heard P) :
  Result (desk.needs.Needs P F)
  := do
  let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global chain.voters
  let voters := alloc.vec.Vec.deref v
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      heard.seen
  desk.needs.Needs.blocks_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst iter self voters

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::post]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.post
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F)
  (t : ((desk.shelf.Shelf P) × (Slice P) × varve.setup.Setup))
  (t1 : (Std.U16 × Std.U16 × Std.U16)) (post : board.Post)
  (p : (Std.U128 × Std.U128)) :
  Result (desk.needs.Needs P F)
  := do
  let (shelf, names, setup) := t
  let (me, round, j) := t1
  let (heads, parts1) := p
  let r ←
    desk.shelf.Shelf.part corecloneCloneInst corecmpOrdInst shelf setup post me
  match r with
  | core.result.Result.Ok _ => ok self
  | core.result.Result.Err o =>
    match o with
    | none => ok self
    | some «name» =>
      let (i, _) := «name»
      let (most, holders) ←
        if i = streams.HEAD
        then do
             let i1 ← lift (UScalar.cast .Usize post.size)
             ok (i1, heads)
        else do
             let i1 ← board.max_part setup post.step
             ok (i1, parts1)
      let i1 ← board.only j
      let i2 ← lift (core.convert.num.FromU64U16.from round)
      let self1 ←
        desk.needs.Needs.want corecloneCloneInst corecmpOrdInst
          coreopsfunctionFnFPairUsizeUsizeUsizeInst self names i1 «name» i2
          most
      if holders != 0#u128
      then
        let i3 ← lift (core.convert.num.FromU64U16.from round)
        desk.needs.Needs.shards corecloneCloneInst corecmpOrdInst
          coreopsfunctionFnFPairUsizeUsizeUsizeInst self1 names holders «name»
          i3 (setup.n, most)
      else ok self1

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::counted]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.counted_loop.body
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize) (me : Std.U16)
  (round : Std.U16) (counted : Slice (Option board.Place))
  (shelf : desk.shelf.Shelf P) (names : Slice P) (setup : varve.setup.Setup)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.needs.Needs P
    F)) (desk.needs.Needs P F))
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
      let i1 ← board.only me
      let i2 ← lift («at».owed &&& i1)
      let parts1 ← if i2 != 0#u128
                   then ok «at».bundles
                   else ok 0#u128
      let i3 ← lift (UScalar.cast .U16 i)
      let i4 ← i3 + 1#u16
      let self1 ←
        desk.needs.Needs.post corecloneCloneInst corecmpOrdInst
          coreopsfunctionFnFPairUsizeUsizeUsizeInst self (shelf, names, setup)
          (me, round, i4) «at».post («at».heads, parts1)
      ok (cont (iter1, self1))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::counted]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.counted_loop
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F)
  (me : Std.U16) (round : Std.U16) (counted : Slice (Option board.Place))
  (shelf : desk.shelf.Shelf P) (names : Slice P) (setup : varve.setup.Setup) :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.counted_loop.body
      corecloneCloneInst corecmpOrdInst
      coreopsfunctionFnFPairUsizeUsizeUsizeInst me round counted shelf names
      setup iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::counted]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.counted
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F)
  (t : ((desk.shelf.Shelf P) × (Slice P) × varve.setup.Setup))
  (p : (Std.U16 × Std.U16)) (counted : Slice (Option board.Place)) :
  Result (desk.needs.Needs P F)
  := do
  let (shelf, names, setup) := t
  let (me, round) := p
  let i := Slice.len counted
  desk.needs.Needs.counted_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst { start := 0#usize, «end» := i }
    self me round counted shelf names setup

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::closed]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.closed_loop.body
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize) (me : Std.U16)
  (working : Std.U16)
  (closed : alloc.collections.vec_deque.VecDeque (Std.U16 × (alloc.sync.Arc
  (alloc.vec.Vec (Option board.Place)))) Global) (shelf : desk.shelf.Shelf P)
  (names : Slice P) (setup : varve.setup.Setup)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.needs.Needs P
    F)) (desk.needs.Needs P F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (i1, _) ←
      alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
        closed i
    if i1 >= working
    then
      let (i2, _) ←
        alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
          closed i
      let (_, a) ←
        alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
          closed i
      let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
      let s := alloc.vec.Vec.deref v
      let self1 ←
        desk.needs.Needs.counted corecloneCloneInst corecmpOrdInst
          coreopsfunctionFnFPairUsizeUsizeUsizeInst self (shelf, names, setup)
          (me, i2) s
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::closed]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.closed_loop
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F)
  (me : Std.U16) (working : Std.U16)
  (closed : alloc.collections.vec_deque.VecDeque (Std.U16 × (alloc.sync.Arc
  (alloc.vec.Vec (Option board.Place)))) Global) (shelf : desk.shelf.Shelf P)
  (names : Slice P) (setup : varve.setup.Setup) :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.closed_loop.body corecloneCloneInst
      corecmpOrdInst coreopsfunctionFnFPairUsizeUsizeUsizeInst me working
      closed shelf names setup iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::closed]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.closed
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F)
  (t : ((desk.shelf.Shelf P) × (Slice P) × varve.setup.Setup))
  (p : (Std.U16 × Std.U16))
  (closed : alloc.collections.vec_deque.VecDeque (Std.U16 × (alloc.sync.Arc
  (alloc.vec.Vec (Option board.Place)))) Global) :
  Result (desk.needs.Needs P F)
  := do
  let (shelf, names, setup) := t
  let (me, working) := p
  let i ← alloc.collections.vec_deque.VecDeque.len closed
  desk.needs.Needs.closed_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst { start := 0#usize, «end» := i }
    self me working closed shelf names setup

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::running]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.running_loop.body
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize) (me : Std.U16)
  (round : Std.U16) (posts1 : Slice (Option board.Place))
  (shelf : desk.shelf.Shelf P) (names : Slice P) (setup : varve.setup.Setup)
  (stand : Bool) (iter : core.ops.range.Range Std.Usize)
  (self : desk.needs.Needs P F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.needs.Needs P
    F)) (desk.needs.Needs P F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let o1 ← Slice.index_usize posts1 i
    match o1 with
    | none => ok (cont (iter1, self))
    | some «at» =>
      let (at1, heads) ←
        if stand
        then ok («at», «at».heads)
        else ok («at», 0#u128)
      let i1 ← lift (UScalar.cast .U16 i)
      let i2 ← i1 + 1#u16
      let self1 ←
        desk.needs.Needs.post corecloneCloneInst corecmpOrdInst
          coreopsfunctionFnFPairUsizeUsizeUsizeInst self (shelf, names, setup)
          (me, round, i2) at1.post (heads, 0#u128)
      ok (cont (iter1, self1))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::running]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.running_loop
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F)
  (me : Std.U16) (round : Std.U16) (posts1 : Slice (Option board.Place))
  (shelf : desk.shelf.Shelf P) (names : Slice P) (setup : varve.setup.Setup)
  (stand : Bool) :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.running_loop.body
      corecloneCloneInst corecmpOrdInst
      coreopsfunctionFnFPairUsizeUsizeUsizeInst me round posts1 shelf names
      setup stand iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::running]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.running
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F)
  (t : ((desk.shelf.Shelf P) × (Slice P) × varve.setup.Setup))
  (t1 : (Std.U16 × Std.U16 × Bool)) (posts1 : Slice (Option board.Place)) :
  Result (desk.needs.Needs P F)
  := do
  let (shelf, names, setup) := t
  let (me, round, stand) := t1
  let i := Slice.len posts1
  desk.needs.Needs.running_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst { start := 0#usize, «end» := i }
    self me round posts1 shelf names setup stand

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::pooled]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.pooled_loop.body
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize) (me : Std.U16)
  (pool : Slice board.Entry) (shelf : desk.shelf.Shelf P) (names : Slice P)
  (setup : varve.setup.Setup) (iter : core.ops.range.Range Std.Usize)
  (self : desk.needs.Needs P F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.needs.Needs P
    F)) (desk.needs.Needs P F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let e ← Slice.index_usize pool i
    match e with
    | board.Entry.Post round sender post _ =>
      let self1 ←
        desk.needs.Needs.post corecloneCloneInst corecmpOrdInst
          coreopsfunctionFnFPairUsizeUsizeUsizeInst self (shelf, names, setup)
          (me, round, sender) post (0#u128, 0#u128)
      ok (cont (iter1, self1))
    | board.Entry.Heads _ _ _ _ _ => ok (cont (iter1, self))
    | board.Entry.Show _ _ _ _ _ => ok (cont (iter1, self))
    | board.Entry.Bundles _ _ _ _ => ok (cont (iter1, self))
    | board.Entry.Root _ _ _ => ok (cont (iter1, self))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::pooled]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.pooled_loop
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F)
  (me : Std.U16) (pool : Slice board.Entry) (shelf : desk.shelf.Shelf P)
  (names : Slice P) (setup : varve.setup.Setup) :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.pooled_loop.body corecloneCloneInst
      corecmpOrdInst coreopsfunctionFnFPairUsizeUsizeUsizeInst me pool shelf
      names setup iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::pooled]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.pooled
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F)
  (t : ((desk.shelf.Shelf P) × (Slice P) × varve.setup.Setup)) (me : Std.U16)
  (pool : Slice board.Entry) :
  Result (desk.needs.Needs P F)
  := do
  let (shelf, names, setup) := t
  let i := Slice.len pool
  desk.needs.Needs.pooled_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst { start := 0#usize, «end» := i }
    self me pool shelf names setup

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::bundle]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.bundle
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F) (p : ((desk.shelf.Shelf P) × (Slice P)))
  (round : Std.U16) (j : Std.U16) (size : Std.U32)
  (digest : Array Std.U8 48#usize) :
  Result (desk.needs.Needs P F)
  := do
  let (shelf, names) := p
  let b ←
    desk.shelf.Shelf.holds corecloneCloneInst corecmpOrdInst shelf
      (streams.BUNDLE, digest)
  if b
  then ok self
  else
    let i ← board.only j
    let i1 ← lift (core.convert.num.FromU64U16.from round)
    let i2 ← lift (UScalar.cast .Usize size)
    desk.needs.Needs.want corecloneCloneInst corecmpOrdInst
      coreopsfunctionFnFPairUsizeUsizeUsizeInst self names i (streams.BUNDLE,
      digest) i1 i2

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::shown]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.shown_loop.body
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize) (round : Std.U16)
  (posts1 : Slice (Option board.Place)) (shelf : desk.shelf.Shelf P)
  (names : Slice P) (iter : core.ops.range.Range Std.Usize)
  (self : desk.needs.Needs P F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.needs.Needs P
    F)) (desk.needs.Needs P F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let o1 ← Slice.index_usize posts1 i
    match o1 with
    | none => ok (cont (iter1, self))
    | some «at» =>
      match «at».show with
      | none => ok (cont (iter1, self))
      | some p =>
        let (size, digest) := p
        let i1 ← lift (UScalar.cast .U16 i)
        let i2 ← i1 + 1#u16
        let self1 ←
          desk.needs.Needs.bundle corecloneCloneInst corecmpOrdInst
            coreopsfunctionFnFPairUsizeUsizeUsizeInst self (shelf, names) round
            i2 size digest
        ok (cont (iter1, self1))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::shown]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.shown_loop
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F)
  (round : Std.U16) (posts1 : Slice (Option board.Place))
  (shelf : desk.shelf.Shelf P) (names : Slice P) :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.shown_loop.body corecloneCloneInst
      corecmpOrdInst coreopsfunctionFnFPairUsizeUsizeUsizeInst round posts1
      shelf names iter1 self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::shown]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.shown
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F) (p : ((desk.shelf.Shelf P) × (Slice P)))
  (round : Std.U16) (posts1 : Slice (Option board.Place)) :
  Result (desk.needs.Needs P F)
  := do
  let (shelf, names) := p
  let i := Slice.len posts1
  desk.needs.Needs.shown_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst { start := 0#usize, «end» := i }
    self round posts1 shelf names

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::offered]: loop body 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.needs.Needs.offered_loop.body
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (session : board.Session) (pool : Slice board.Entry)
  (shelf : desk.shelf.Shelf P) (names : Slice P)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (desk.needs.Needs P
    F)) (desk.needs.Needs P F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let e ← Slice.index_usize pool i
    match e with
    | board.Entry.Post _ _ _ _ => ok (cont (iter1, self))
    | board.Entry.Heads _ _ _ _ _ => ok (cont (iter1, self))
    | board.Entry.Show _ sender size digest _ =>
      let e1 ← Slice.index_usize pool i
      let b ← board.Session.admits session e1
      if b
      then
        let self1 ←
          desk.needs.Needs.bundle corecloneCloneInst corecmpOrdInst
            coreopsfunctionFnFPairUsizeUsizeUsizeInst self (shelf, names)
            session.round sender size digest
        ok (cont (iter1, self1))
      else ok (cont (iter1, self))
    | board.Entry.Bundles _ _ _ _ => ok (cont (iter1, self))
    | board.Entry.Root _ _ _ => ok (cont (iter1, self))

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::offered]: loop 0:
    Source: 'prepared/src/desk/needs.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.needs.Needs.offered_loop
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : desk.needs.Needs P F)
  (session : board.Session) (pool : Slice board.Entry)
  (shelf : desk.shelf.Shelf P) (names : Slice P) :
  Result (desk.needs.Needs P F)
  := do
  loop
    (fun (iter1, self1) => desk.needs.Needs.offered_loop.body
      corecloneCloneInst corecmpOrdInst
      coreopsfunctionFnFPairUsizeUsizeUsizeInst session pool shelf names iter1
      self1)
    (iter, self)

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::offered]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.offered
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F) (p : ((desk.shelf.Shelf P) × (Slice P)))
  (session : board.Session) (pool : Slice board.Entry) :
  Result (desk.needs.Needs P F)
  := do
  let (shelf, names) := p
  let i := Slice.len pool
  desk.needs.Needs.offered_loop corecloneCloneInst corecmpOrdInst
    coreopsfunctionFnFPairUsizeUsizeUsizeInst { start := 0#usize, «end» := i }
    self session pool shelf names

/-- [chain_prepared::desk::needs::{chain_prepared::desk::needs::Needs<P, F>}::session]:
    Source: 'prepared/src/desk/needs.rs' -/
def _root_.chain_prepared.desk.needs.Needs.session
  {P : Type} {F : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P) (coreopsfunctionFnFPairUsizeUsizeUsizeInst
  : core.ops.function.Fn F (Std.Usize × Std.Usize) Std.Usize)
  (self : desk.needs.Needs P F)
  (t : ((desk.shelf.Shelf P) × (Slice P) × board.Session))
  (p : (Std.U16 × (Option Std.U16)))
  (closed : alloc.collections.vec_deque.VecDeque (Std.U16 × (alloc.sync.Arc
  (alloc.vec.Vec (Option board.Place)))) Global) (pool : Slice board.Entry) :
  Result (desk.needs.Needs P F)
  := do
  let (shelf, names, session) := t
  let (me, working) := p
  let b ← board.Session.listed session me
  if b
  then
    let setup ←
      alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global session.setup
    let self1 ←
      match working with
      | none => ok self
      | some working1 =>
        desk.needs.Needs.closed corecloneCloneInst corecmpOrdInst
          coreopsfunctionFnFPairUsizeUsizeUsizeInst self (shelf, names, setup)
          (me, working1) closed
    let b1 ← desk.shelf.stand session.stage
    let s := alloc.vec.Vec.deref session.posts
    let self2 ←
      desk.needs.Needs.running corecloneCloneInst corecmpOrdInst
        coreopsfunctionFnFPairUsizeUsizeUsizeInst self1 (shelf, names, setup)
        (me, session.round, b1) s
    let self3 ←
      desk.needs.Needs.pooled corecloneCloneInst corecmpOrdInst
        coreopsfunctionFnFPairUsizeUsizeUsizeInst self2 (shelf, names, setup)
        me pool
    let s1 := alloc.vec.Vec.deref session.posts
    let self4 ←
      desk.needs.Needs.shown corecloneCloneInst corecmpOrdInst
        coreopsfunctionFnFPairUsizeUsizeUsizeInst self3 (shelf, names)
        session.round s1
    desk.needs.Needs.offered corecloneCloneInst corecmpOrdInst
      coreopsfunctionFnFPairUsizeUsizeUsizeInst self4 (shelf, names) session
      pool
  else ok self

end chain_prepared
