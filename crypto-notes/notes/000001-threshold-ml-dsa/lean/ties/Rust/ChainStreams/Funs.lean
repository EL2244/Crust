-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainStreams.Types
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.MapMore
import Rust.Std.Extra.SortUnstable
import Rust.Std.Extra.TripleEq
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- Trait implementation: [core::array::equality::{impl core::cmp::Eq for [T; N]}]
    Source: 'core/src/array/equality.rs' -/
@[reducible]
def _root_.chain_prepared.Array.Insts.CoreCmpEq {T : Type} (N : Std.Usize) (cmpEqInst : core.cmp.Eq
  T) : core.cmp.Eq (Array T N) := {
  partialEqInst := Array.Insts.CoreCmpPartialEqArray N cmpEqInst.partialEqInst
}

/-- Trait implementation: [core::array::{impl core::cmp::PartialOrd<[T; N]> for [T; N]}]
    Source: 'core/src/array/mod.rs' -/
@[reducible]
def _root_.chain_prepared.Array.Insts.CoreCmpPartialOrdArray {T : Type} (N : Std.Usize)
  (cmpPartialOrdInst : core.cmp.PartialOrd T T) : core.cmp.PartialOrd (Array T
  N) (Array T N) := {
  partialEqInst := Array.Insts.CoreCmpPartialEqArray N
    cmpPartialOrdInst.partialEqInst
  partial_cmp := Array.Insts.CoreCmpPartialOrdArray.partial_cmp
    cmpPartialOrdInst
}

/-- Trait implementation: [core::array::{impl core::cmp::Ord for [T; N]}]
    Source: 'core/src/array/mod.rs' -/
@[reducible]
impl_def Array.Insts.CoreCmpOrd {T : Type} (N : Std.Usize) (cmpOrdInst :
  core.cmp.Ord T) : core.cmp.Ord (Array T N) := {
  eqInst := Array.Insts.CoreCmpEq N cmpOrdInst.eqInst
  partialOrdInst := Array.Insts.CoreCmpPartialOrdArray N
    cmpOrdInst.partialOrdInst
  cmp := Array.Insts.CoreCmpOrd.cmp cmpOrdInst
  max := core.cmp.Ord.max.trait_default (Array.Insts.CoreCmpOrd N cmpOrdInst)
  min := core.cmp.Ord.min.trait_default (Array.Insts.CoreCmpOrd N cmpOrdInst)
}

/-- Trait implementation: [core::borrow::{impl core::borrow::Borrow<T> for T}]
    Source: 'core/src/borrow.rs' -/
@[reducible]
def _root_.chain_prepared.core.borrow.Borrow.Blanket (T : Type) : core.borrow.Borrow T T := {
  borrow := core.borrow.Borrow.Blanket.borrow
}

/-- Trait implementation: [core::tuple::{impl core::cmp::Eq for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.chain_prepared.Pair.Insts.CoreCmpEq {U : Type} {T : Type} (cmpEqInst : core.cmp.Eq U)
  (cmpEqInst1 : core.cmp.Eq T) : core.cmp.Eq (U × T) := {
  partialEqInst := Pair.Insts.CoreCmpPartialEqPair cmpEqInst.partialEqInst
    cmpEqInst1.partialEqInst
}

/-- Trait implementation: [core::tuple::{impl core::cmp::PartialOrd<(U, T)> for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.chain_prepared.Pair.Insts.CoreCmpPartialOrdPair {U : Type} {T : Type} (cmpPartialOrdInst :
  core.cmp.PartialOrd U U) (cmpPartialOrdInst1 : core.cmp.PartialOrd T T) :
  core.cmp.PartialOrd (U × T) (U × T) := {
  partialEqInst := Pair.Insts.CoreCmpPartialEqPair
    cmpPartialOrdInst.partialEqInst cmpPartialOrdInst1.partialEqInst
  partial_cmp := Pair.Insts.CoreCmpPartialOrdPair.partial_cmp cmpPartialOrdInst
    cmpPartialOrdInst1
}

/-- Trait implementation: [core::tuple::{impl core::cmp::Ord for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
impl_def Pair.Insts.CoreCmpOrd {U : Type} {T : Type} (cmpOrdInst : core.cmp.Ord
  U) (cmpOrdInst1 : core.cmp.Ord T) : core.cmp.Ord (U × T) := {
  eqInst := Pair.Insts.CoreCmpEq cmpOrdInst.eqInst cmpOrdInst1.eqInst
  partialOrdInst := Pair.Insts.CoreCmpPartialOrdPair cmpOrdInst.partialOrdInst
    cmpOrdInst1.partialOrdInst
  cmp := Pair.Insts.CoreCmpOrd.cmp cmpOrdInst cmpOrdInst1
  max := core.cmp.Ord.max.trait_default (Pair.Insts.CoreCmpOrd cmpOrdInst
    cmpOrdInst1)
  min := core.cmp.Ord.min.trait_default (Pair.Insts.CoreCmpOrd cmpOrdInst
    cmpOrdInst1)
}

/-- Trait implementation: [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}]
    Source: 'alloc/src/vec/mod.rs' -/
@[reducible]
def _root_.chain_prepared.alloc.vec.Vec.Insts.CoreDefaultDefault (T : Type) : core.default.Default
  (alloc.vec.Vec T) := {
  default := alloc.vec.Vec.Insts.CoreDefaultDefault.default T
}

/-- [chain_prepared::streams::CHUNK]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible]
def _root_.chain_prepared.streams.CHUNK : Result Std.Usize := 64#usize * 1024#usize

/-- [chain_prepared::streams::WINDOW]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.WINDOW : Std.Usize := 16#usize

/-- [chain_prepared::streams::WAIT]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible]
def _root_.chain_prepared.streams.WAIT : (Std.U64 × Std.U64) := (4#u64, 256#u64)

/-- [chain_prepared::streams::REFILL]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.REFILL : Std.U64 := 16#u64

/-- [chain_prepared::streams::SAVED]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible]
def _root_.chain_prepared.streams.SAVED : Result Std.U64 := do
  let i ← streams.CHUNK
  let i1 ← lift (UScalar.cast .U64 i)
  64#u64 * i1

/-- [chain_prepared::streams::MARKS]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.MARKS : Std.Usize := 1024#usize

/-- [chain_prepared::streams::BUNDLE]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.BUNDLE : Std.U8 := 2#u8

/-- [chain_prepared::streams::SHARD]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.SHARD : Std.U8 := 8#u8

/-- [chain_prepared::streams::AGAIN]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.AGAIN : Std.U8 := 128#u8

/-- [chain_prepared::streams::{impl core::default::Default for chain_prepared::streams::Gathered<S>}::default]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Gathered.Insts.CoreDefaultDefault.default
  (S : Type) : Result (streams.Gathered S) := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Array Std.U8 48#usize)
      (alloc.collections.btree.map.BTreeMap Std.U16 S Global)
  ok bm

/-- Trait implementation: [chain_prepared::streams::{impl core::default::Default for chain_prepared::streams::Gathered<S>}]
    Source: 'prepared/src/streams.rs' -/
@[reducible]
def _root_.chain_prepared.streams.Gathered.Insts.CoreDefaultDefault (S : Type) : core.default.Default
  (streams.Gathered S) := {
  default := streams.Gathered.Insts.CoreDefaultDefault.default S
}

/-- [chain_prepared::streams::{chain_prepared::streams::Gathered<S>}::gather]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Gathered.gather
  {S : Type} (self : streams.Gathered S) (f : Std.Usize) (k : Std.U16)
  (top : Array Std.U8 48#usize) (shard : S) :
  Result ((Option (alloc.collections.btree.map.BTreeMap Std.U16 S Global)) ×
    (streams.Gathered S))
  := do
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Array Std.U8 48#usize))
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) (Array.Insts.CoreCmpOrd
      48#usize core.cmp.OrdU8) self top
  let under ←
    match o with
    | none => alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U16 S
    | some under1 => ok under1
  let (_, under1) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      core.cmp.OrdU16 under k shard
  let i ←
    alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal under1
  if i > f
  then ok (some under1, bm)
  else
    let (_, bm1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) bm top under1
    ok (none, bm1)

/-- [chain_prepared::streams::keys]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.keys_loop.body
  {K : Type} {V : Type} (corecloneCloneInst : core.clone.Clone K)
  (iter : alloc.collections.btree.map.Iter K V) (out : alloc.vec.Vec K) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter K V) × (alloc.vec.Vec
    K)) (alloc.vec.Vec K))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (key, _) := p
    let t ← corecloneCloneInst.clone key
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [chain_prepared::streams::keys]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.keys_loop
  {K : Type} {V : Type} (corecloneCloneInst : core.clone.Clone K)
  (iter : alloc.collections.btree.map.Iter K V) (out : alloc.vec.Vec K) :
  Result (alloc.vec.Vec K)
  := do
  loop
    (fun (iter1, out1) => streams.keys_loop.body corecloneCloneInst iter1 out1)
    (iter, out)

/-- [chain_prepared::streams::keys]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.keys
  {K : Type} {V : Type} (corecloneCloneInst : core.clone.Clone K)
  (map : alloc.collections.btree.map.BTreeMap K V Global) :
  Result (alloc.vec.Vec K)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal map
  streams.keys_loop corecloneCloneInst iter (alloc.vec.Vec.new K)

/-- [chain_prepared::streams::get_or]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.get_or
  {K : Type} {V : Type} (corecmpOrdInst : core.cmp.Ord K) (coremarkerCopyInst :
  core.marker.Copy V) (map : alloc.collections.btree.map.BTreeMap K V Global)
  (key : K) (other : V) :
  Result V
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket K) corecmpOrdInst corecmpOrdInst map key
  match o with
  | none => ok other
  | some value => ok value

/-- [chain_prepared::streams::remove_all]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.remove_all_loop.body
  {K : Type} {V : Type} (corecmpOrdInst : core.cmp.Ord K) (gone : Slice K)
  (iter : core.ops.range.Range Std.Usize)
  (map : alloc.collections.btree.map.BTreeMap K V Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap K V Global))
    (alloc.collections.btree.map.BTreeMap K V Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done map)
  | some i =>
    let t ← Slice.index_usize gone i
    let (_, map1) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket K) corecmpOrdInst corecmpOrdInst map t
    ok (cont (iter1, map1))

/-- [chain_prepared::streams::remove_all]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.remove_all_loop
  {K : Type} {V : Type} (corecmpOrdInst : core.cmp.Ord K)
  (iter : core.ops.range.Range Std.Usize)
  (map : alloc.collections.btree.map.BTreeMap K V Global) (gone : Slice K) :
  Result (alloc.collections.btree.map.BTreeMap K V Global)
  := do
  loop
    (fun (iter1, map1) => streams.remove_all_loop.body corecmpOrdInst gone
      iter1 map1)
    (iter, map)

/-- [chain_prepared::streams::remove_all]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.remove_all
  {K : Type} {V : Type} (corecmpOrdInst : core.cmp.Ord K)
  (map : alloc.collections.btree.map.BTreeMap K V Global) (gone : Slice K) :
  Result (alloc.collections.btree.map.BTreeMap K V Global)
  := do
  let i := Slice.len gone
  streams.remove_all_loop corecmpOrdInst { start := 0#usize, «end» := i } map
    gone

/-- [chain_prepared::streams::address]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.address_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (peer : P)
  (iter : alloc.vec.into_iter.IntoIter streams.Message)
  (out : alloc.vec.Vec (P × streams.Message)) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter streams.Message) ×
    (alloc.vec.Vec (P × streams.Message))) (alloc.vec.Vec (P ×
    streams.Message)))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done out)
  | some message =>
    let t ← corecloneCloneInst.clone peer
    let out1 ← alloc.vec.Vec.push out (t, message)
    ok (cont (iter1, out1))

/-- [chain_prepared::streams::address]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.address_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  (iter : alloc.vec.into_iter.IntoIter streams.Message)
  (out : alloc.vec.Vec (P × streams.Message)) (peer : P) :
  Result (alloc.vec.Vec (P × streams.Message))
  := do
  loop
    (fun (iter1, out1) => streams.address_loop.body corecloneCloneInst peer
      iter1 out1)
    (iter, out)

/-- [chain_prepared::streams::address]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.address
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  (out : alloc.vec.Vec (P × streams.Message)) (peer : P)
  (messages : alloc.vec.Vec streams.Message) :
  Result (alloc.vec.Vec (P × streams.Message))
  := do
  let iter ← alloc.vec.IntoIteratorVec.into_iter messages
  streams.address_loop corecloneCloneInst iter out peer

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::new]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.new : Result streams.Stream := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new Std.Usize (Std.Usize ×
      (alloc.vec.Vec Std.U8))
  ok
    {
      order := 0#u64,
      most := 0#usize,
      held := (alloc.vec.Vec.new Std.U8),
      ahead := bm,
      «open» := none,
      repeated := none,
      again := (0#usize, 0#usize),
      asked := 0#usize,
      sent := (0#u64, 0#u64),
      since := 0#u64,
      misses := 0#u32,
      leave := 0#u64,
      yields := false,
      done := false
    }

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::flying]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.flying (self : streams.Stream) : Result Std.Usize := do
  match self.open with
  | none => ok 0#usize
  | some «end» =>
    let i ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize «end» self.most
    let i1 := alloc.vec.Vec.len self.held
    ok (core.num.Usize.saturating_sub i i1)

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::waiting]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.waiting (self : streams.Stream) : Result Bool := do
  match self.open with
  | none => ok (¬ self.done)
  | some «end» => if self.done
                  then ok false
                  else ok («end» < self.most)

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::ask]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.ask
  (self : streams.Stream) (now : Std.U64) (room : Std.Usize)
  (again : Std.Usize) :
  Result ((Option ((Std.U32 × Std.U8 × Std.U8) × Std.Usize × Std.Usize)) ×
    streams.Stream)
  := do
  let (o, «at») ←
    match self.open with
    | none => let at1 := alloc.vec.Vec.len self.held
              ok (none, at1)
    | some «end» => ok (self.open, «end»)
  let rest ← lift (core.num.Usize.saturating_sub self.most «at»)
  let count ←
    if rest <= room
    then
      do
      let i ← streams.CHUNK
      let i1 ← core.num.Usize.div_ceil rest i
      core.cmp.Ord.max.trait_default core.cmp.OrdUsize i1 1#usize
    else do
         let i ← streams.CHUNK
         room / i
  if count = 0#usize
  then ok (none, { self with «open» := o })
  else
    let (p, twice, left) ←
      if «at» < self.asked
      then
        let b := core.option.Option.is_some o
        if b
        then ok (self.again, 0#usize, again)
        else
          if «at» < self.asked
          then
            do
            let twice1 ←
              if self.yields
              then
                if rest >= again
                then ok 0#usize
                else
                  do
                  let i ← streams.CHUNK
                  let i1 ← core.num.Usize.div_ceil again i
                  core.cmp.Ord.min.trait_default core.cmp.OrdUsize count i1
              else
                do
                let i ← streams.CHUNK
                let i1 ← core.num.Usize.div_ceil again i
                core.cmp.Ord.min.trait_default core.cmp.OrdUsize count i1
            let i ← streams.CHUNK
            let i1 ← twice1 * i
            let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize rest i1
            let left1 ← lift (core.num.Usize.saturating_sub again i2)
            let i3 ← streams.CHUNK
            let i4 ← twice1 * i3
            let i5 ← «at» + i4
            ok ((i5, self.asked), twice1, left1)
          else ok (self.again, count, again)
      else
        if «at» < self.asked
        then
          do
          let twice1 ←
            if self.yields
            then
              if rest >= again
              then ok 0#usize
              else
                do
                let i ← streams.CHUNK
                let i1 ← core.num.Usize.div_ceil again i
                core.cmp.Ord.min.trait_default core.cmp.OrdUsize count i1
            else
              do
              let i ← streams.CHUNK
              let i1 ← core.num.Usize.div_ceil again i
              core.cmp.Ord.min.trait_default core.cmp.OrdUsize count i1
          let i ← streams.CHUNK
          let i1 ← twice1 * i
          let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize rest i1
          let left1 ← lift (core.num.Usize.saturating_sub again i2)
          let i3 ← streams.CHUNK
          let i4 ← twice1 * i3
          let i5 ← «at» + i4
          ok ((i5, self.asked), twice1, left1)
        else ok (self.again, count, again)
    let i ← streams.CHUNK
    let i1 ← count * i
    let «end» ← «at» + i1
    let first ←
      if self.asked = 0#usize
      then ok now
      else let (now1, _) := self.sent
           ok now1
    let i2 ← if twice > 0#usize
             then ok now
             else ok self.leave
    let i3 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize self.asked «end»
    let i4 ← lift (UScalar.cast .U32 «at»)
    let i5 ← lift (UScalar.cast .U8 count)
    let i6 ← lift (UScalar.cast .U8 twice)
    let i7 ← streams.CHUNK
    let i8 ← count * i7
    let i9 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize rest i8
    let i10 ← room - i9
    ok (some ((i4, i5, i6), i10, left),
      {
        self
          with
          «open» := (some «end»),
          again := p,
          asked := i3,
          sent := (first, now),
          since := now,
          leave := i2,
          yields := false
      })

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::due]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.due
  (self : streams.Stream) (wait : Std.U64) (now : Std.U64) : Result Bool := do
  let b := core.option.Option.is_some self.open
  if b
  then let i ← self.since + wait
       ok (i <= now)
  else ok false

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::renew]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.renew
  (self : streams.Stream) (first : Std.U64) (now : Std.U64) :
  Result streams.Stream
  := do
  let (_, i) := self.sent
  if first <= i
  then ok { self with since := now }
  else ok self

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::add]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.add
  (self : streams.Stream) (total : Std.Usize) (bytes1 : Slice Std.U8) :
  Result (Bool × streams.Stream)
  := do
  let i := alloc.vec.Vec.len self.held
  let i1 := Slice.len bytes1
  let next ← i + i1
  if total > self.most
  then
    ok (false, { self with held := (alloc.vec.Vec.new Std.U8), done := true })
  else
    if next > total
    then
      ok (false,
        { self with held := (alloc.vec.Vec.new Std.U8), done := true })
    else
      if next < total
      then
        let i2 := Slice.len bytes1
        let i3 ← streams.CHUNK
        if i2 < i3
        then
          ok (false,
            { self with held := (alloc.vec.Vec.new Std.U8), done := true })
        else
          let v ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.held bytes1
          ok (true,
            { self with held := v, misses := 0#u32, done := (next = total) })
      else
        let v ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.held bytes1
        ok (true,
          { self with held := v, misses := 0#u32, done := (next = total) })

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::append]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Stream.append_loop.body
  (i : Std.U64) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (bm : alloc.collections.btree.map.BTreeMap Std.Usize (Std.Usize ×
  (alloc.vec.Vec Std.U8)) Global) (o : Option Std.Usize)
  (o1 : Option Std.Usize) (p : (Std.Usize × Std.Usize)) (i2 : Std.Usize)
  (p1 : (Std.U64 × Std.U64)) (i3 : Std.U64) (i4 : Std.U32) (i5 : Std.U64)
  (b : Bool) (b1 : Bool) (fits : Bool) (more : Bool) :
  Result (ControlFlow (Std.U64 × Std.Usize × (alloc.vec.Vec Std.U8) ×
    (alloc.collections.btree.map.BTreeMap Std.Usize (Std.Usize × (alloc.vec.Vec
    Std.U8)) Global) × (Option Std.Usize) × (Option Std.Usize) × (Std.Usize ×
    Std.Usize) × Std.Usize × (Std.U64 × Std.U64) × Std.U64 × Std.U32 × Std.U64
    × Bool × Bool × Bool × Bool) (Std.U64 × Std.Usize × (alloc.vec.Vec Std.U8)
    × (alloc.collections.btree.map.BTreeMap Std.Usize (Std.Usize ×
    (alloc.vec.Vec Std.U8)) Global) × (Option Std.Usize) × (Option Std.Usize) ×
    (Std.Usize × Std.Usize) × Std.Usize × (Std.U64 × Std.U64) × Std.U64 ×
    Std.U32 × Std.U64 × Bool × Bool × Bool))
  := do
  if more
  then
    let i6 := alloc.vec.Vec.len v
    let (o2, bm1) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.Usize) core.cmp.OrdUsize
        core.cmp.OrdUsize bm i6
    match o2 with
    | none =>
      ok (cont (i, i1, v, bm1, o, o1, p, i2, p1, i3, i4, i5, b, b1, fits,
        false))
    | some p2 =>
      let (total, bytes1) := p2
      let s := alloc.vec.Vec.deref bytes1
      let (fits1, self) ←
        streams.Stream.add
          {
            order := i,
            most := i1,
            held := v,
            ahead := bm1,
            «open» := o,
            repeated := o1,
            again := p,
            asked := i2,
            sent := p1,
            since := i3,
            misses := i4,
            leave := i5,
            yields := b,
            done := b1
          } total s
      ok (cont (self.order, self.most, self.held, self.ahead, self.open,
        self.repeated, self.again, self.asked, self.sent, self.since,
        self.misses, self.leave, self.yields, self.done, fits1, ¬ self.done))
  else ok (done (i, i1, v, bm, o, o1, p, i2, p1, i3, i4, i5, b, b1, fits))

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::append]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Stream.append_loop
  (i : Std.U64) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (bm : alloc.collections.btree.map.BTreeMap Std.Usize (Std.Usize ×
  (alloc.vec.Vec Std.U8)) Global) (o : Option Std.Usize)
  (o1 : Option Std.Usize) (p : (Std.Usize × Std.Usize)) (i2 : Std.Usize)
  (p1 : (Std.U64 × Std.U64)) (i3 : Std.U64) (i4 : Std.U32) (i5 : Std.U64)
  (b : Bool) (b1 : Bool) (fits : Bool) (more : Bool) :
  Result (Std.U64 × Std.Usize × (alloc.vec.Vec Std.U8) ×
    (alloc.collections.btree.map.BTreeMap Std.Usize (Std.Usize × (alloc.vec.Vec
    Std.U8)) Global) × (Option Std.Usize) × (Option Std.Usize) × (Std.Usize ×
    Std.Usize) × Std.Usize × (Std.U64 × Std.U64) × Std.U64 × Std.U32 × Std.U64
    × Bool × Bool × Bool)
  := do
  loop
    (fun (i6, i7, v1, bm1, o2, o3, p2, i8, p3, i9, i10, i11, b2, b3, fits1,
      more1) => streams.Stream.append_loop.body i6 i7 v1 bm1 o2 o3 p2 i8 p3 i9
      i10 i11 b2 b3 fits1 more1)
    (i, i1, v, bm, o, o1, p, i2, p1, i3, i4, i5, b, b1, fits, more)

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::append]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.append
  (self : streams.Stream) (total : Std.Usize) (bytes1 : Slice Std.U8) :
  Result ((Option (alloc.vec.Vec Std.U8)) × streams.Stream)
  := do
  let (fits, self1) ← streams.Stream.add self total bytes1
  let (i, i1, v, bm, o, o1, p, i2, p1, i3, i4, i5, b, b1, fits1) ←
    streams.Stream.append_loop self1.order self1.most self1.held self1.ahead
      self1.open self1.repeated self1.again self1.asked self1.sent self1.since
      self1.misses self1.leave self1.yields self1.done fits (¬ self1.done)
  if fits1
  then
    if b1
    then
      let (v1, v2) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
      ok (some v1,
        {
          order := i,
          most := i1,
          held := v2,
          ahead := bm,
          «open» := o,
          repeated := o1,
          again := p,
          asked := i2,
          sent := p1,
          since := i3,
          misses := i4,
          leave := i5,
          yields := b,
          done := true
        })
    else
      ok (none,
        {
          order := i,
          most := i1,
          held := v,
          ahead := bm,
          «open» := o,
          repeated := o1,
          again := p,
          asked := i2,
          sent := p1,
          since := i3,
          misses := i4,
          leave := i5,
          yields := b,
          done := false
        })
  else
    ok (none,
      {
        order := i,
        most := i1,
        held := v,
        ahead := bm,
        «open» := o,
        repeated := o1,
        again := p,
        asked := i2,
        sent := p1,
        since := i3,
        misses := i4,
        leave := i5,
        yields := b,
        done := b1
      })

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::gap]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.gap
  (self : streams.Stream) : Result (Option Std.Usize) := do
  let i ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.ahead
  let (o, _) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      i
  match o with
  | none => ok none
  | some p => let («at», _) := p
              ok (some «at»)

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::lost]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.lost
  (self : streams.Stream) (p : (Bool × Bool)) (total : Std.Usize)
  («from» : Std.Usize) :
  Result Bool
  := do
  let (marked, old) := p
  let held := alloc.vec.Vec.len self.held
  let (i, i1) := self.again
  let «end» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i total
  let last : Bool ←
    if marked
    then
      if «from» < «end»
      then
        do
        let i2 ← streams.CHUNK
        let i3 ← «from» + i2
        if «end» <= i3
        then ok (held < i1)
        else ok false
      else ok false
    else ok false
  let b := core.option.Option.is_some self.repeated
  let drawn : Bool ←
    if b
    then
      if held < i
      then if old
           then ok true
           else ok («from» < i1)
      else ok false
    else ok false
  if last
  then ok true
  else
    if drawn
    then ok false
    else
      let b1 ←
        alloc.collections.btree.map.BTreeMap.is_empty
          core.core.clone.CloneGlobal self.ahead
      ok (¬ b1)

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::judge]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.judge
  (self : streams.Stream) (how : (Bool × Bool)) (total : Std.Usize)
  («from» : Std.Usize) :
  Result (Std.Usize × streams.Stream)
  := do
  let held := alloc.vec.Vec.len self.held
  if self.done
  then
    let bm ←
      alloc.collections.btree.map.BTreeMap.clear core.core.clone.CloneGlobal
        self.ahead
    let i ← streams.CHUNK
    ok (i, { self with ahead := bm, «open» := none })
  else
    let b ← streams.Stream.lost self how total «from»
    if b
    then
      let o ← streams.Stream.gap self
      let (p, «end») ←
        match o with
        | none => let (_, end1) := self.again
                  ok (self.again, end1)
        | some «at» => ok (self.again, «at»)
      let i ← «end» - held
      ok (i, { self with «open» := none, repeated := (some held), again := p })
    else
      match self.open with
      | none => let i ← streams.CHUNK
                ok (i, self)
      | some «end» =>
        if «end» <= held
        then let i ← streams.CHUNK
             ok (i, { self with «open» := none })
        else let i ← streams.CHUNK
             ok (i, self)

/-- [chain_prepared::streams::{chain_prepared::streams::Stream}::take]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Stream.take
  (self : streams.Stream) (how : (Bool × Bool)) (total : Std.Usize)
  («from» : Std.Usize) (bytes1 : Slice Std.U8) :
  Result ((Std.Usize × (Option (alloc.vec.Vec Std.U8))) × streams.Stream)
  := do
  let held := alloc.vec.Vec.len self.held
  let bm ←
    if «from» > held
    then
      do
      let i ← streams.CHUNK
      let i1 ← «from» % i
      if i1 = 0#usize
      then
        let i2 := Slice.len bytes1
        let i3 ← «from» + i2
        if i3 <= self.most
        then
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes1
          let (_, bm1) ←
            alloc.collections.btree.map.BTreeMap.insert
              core.core.clone.CloneGlobal core.cmp.OrdUsize self.ahead «from»
              (total, v)
          ok bm1
        else ok self.ahead
      else ok self.ahead
    else ok self.ahead
  let (self1, whole) ←
    if «from» = held
    then
      do
      let (whole1, self2) ←
        streams.Stream.append { self with ahead := bm } total bytes1
      ok (self2, whole1)
    else ok ({ self with ahead := bm }, none)
  let (i, self2) ← streams.Stream.judge self1 how total «from»
  ok ((i, whole), self2)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::new]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.new : Result streams.Lane := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U8 × (Array Std.U8
      48#usize)) streams.Stream
  let bm1 ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U8 × (Array Std.U8
      48#usize)) (Std.Usize × Std.U32 × Std.U64)
  let (i, _) := streams.WAIT
  ok
    {
      streams := bm,
      stale := bm1,
      heard := 0#u64,
      came := 0#u64,
      wait := i,
      ended := 0#u64
    }

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::flying]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.flying_loop0.body
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  streams.Stream) (sum : Std.Usize) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) streams.Stream) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done sum)
  | some p =>
    let (_, stream) := p
    let i ← streams.Stream.flying stream
    let sum1 ← lift (core.num.Usize.saturating_add sum i)
    ok (cont (iter1, sum1))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::flying]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.flying_loop0
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  streams.Stream) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => streams.Lane.flying_loop0.body iter1 sum1)
    (iter, sum)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::flying]: loop body 1:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.flying_loop1.body
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  (Std.Usize × Std.U32 × Std.U64)) (sum : Std.Usize) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) (Std.Usize × Std.U32 × Std.U64)) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done sum)
  | some p =>
    let (_, (i, _, _)) := p
    let sum1 ← lift (core.num.Usize.saturating_add sum i)
    ok (cont (iter1, sum1))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::flying]: loop 1:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.flying_loop1
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  (Std.Usize × Std.U32 × Std.U64)) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => streams.Lane.flying_loop1.body iter1 sum1)
    (iter, sum)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::flying]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.flying (self : streams.Lane) : Result Std.Usize := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.streams
  let sum ← streams.Lane.flying_loop0 iter 0#usize
  let iter1 ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.stale
  streams.Lane.flying_loop1 iter1 sum

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::waiting]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.waiting_loop.body
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  streams.Stream)
  (out : alloc.vec.Vec ((Std.U64 × Std.U32) × (Std.U8 × (Array Std.U8
  48#usize)))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) streams.Stream) × (alloc.vec.Vec ((Std.U64 × Std.U32) ×
    (Std.U8 × (Array Std.U8 48#usize))))) (alloc.vec.Vec ((Std.U64 × Std.U32) ×
    (Std.U8 × (Array Std.U8 48#usize)))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let («name», stream) := p
    let b ← streams.Stream.waiting stream
    if b
    then
      let out1 ← alloc.vec.Vec.push out ((stream.order, stream.misses), «name»)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::waiting]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.waiting_loop
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  streams.Stream)
  (out : alloc.vec.Vec ((Std.U64 × Std.U32) × (Std.U8 × (Array Std.U8
  48#usize)))) :
  Result (alloc.vec.Vec ((Std.U64 × Std.U32) × (Std.U8 × (Array Std.U8
    48#usize))))
  := do
  loop
    (fun (iter1, out1) => streams.Lane.waiting_loop.body iter1 out1)
    (iter, out)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::waiting]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.waiting
  (self : streams.Lane) :
  Result (alloc.vec.Vec ((Std.U64 × Std.U32) × (Std.U8 × (Array Std.U8
    48#usize))))
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.streams
  let out ←
    streams.Lane.waiting_loop iter (alloc.vec.Vec.new ((Std.U64 × Std.U32) ×
      (Std.U8 × (Array Std.U8 48#usize))))
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 ←
    core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU32)
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) s
  ok (deref_mut_back s1)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::ask]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.ask
  (self : streams.Lane) («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (now : Std.U64) (room : Std.Usize) (again : Std.Usize) :
  Result ((Option ((Std.U32 × Std.U8 × Std.U8) × Std.Usize × Std.Usize)) ×
    streams.Lane)
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.streams «name»
  match o with
  | none => let bm := get_mut_back none
            ok (none, { self with streams := bm })
  | some stream =>
    let (o1, stream1) ← streams.Stream.ask stream now room again
    let bm := get_mut_back (some stream1)
    ok (o1, { self with streams := bm })

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::fill]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.fill_loop.body
  (now : Std.U64)
  (waiting : alloc.vec.Vec ((Std.U64 × Std.U32) × (Std.U8 × (Array Std.U8
  48#usize)))) (self : streams.Lane) (again : Std.Usize) (room : Std.Usize)
  (out : alloc.vec.Vec streams.Message) (i : Std.Usize) :
  Result (ControlFlow (streams.Lane × Std.Usize × Std.Usize × (alloc.vec.Vec
    streams.Message) × Std.Usize) ((alloc.vec.Vec streams.Message) ×
    streams.Lane))
  := do
  let i1 := alloc.vec.Vec.len waiting
  if i < i1
  then
    let (_, «name») ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Std.U64 ×
        Std.U32) × (Std.U8 × (Array Std.U8 48#usize)))) waiting i
    let (o, self1) ← streams.Lane.ask self «name» now room again
    match o with
    | none =>
      let i2 := alloc.vec.Vec.len waiting
      ok (cont (self1, again, room, out, i2))
    | some t =>
      let ((i2, i3, i4), room_left, again_left) := t
      let out1 ← alloc.vec.Vec.push out (streams.Message.Want «name» i2 i3 i4)
      let i5 ← i + 1#usize
      ok (cont ({ self1 with heard := now }, again_left, room_left, out1, i5))
  else ok (done (out, self))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::fill]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.fill_loop
  (self : streams.Lane) (now : Std.U64) (again : Std.Usize) (room : Std.Usize)
  (waiting : alloc.vec.Vec ((Std.U64 × Std.U32) × (Std.U8 × (Array Std.U8
  48#usize)))) (out : alloc.vec.Vec streams.Message) (i : Std.Usize) :
  Result ((alloc.vec.Vec streams.Message) × streams.Lane)
  := do
  loop
    (fun (self1, again1, room1, out1, i1) => streams.Lane.fill_loop.body now
      waiting self1 again1 room1 out1 i1)
    (self, again, room, out, i)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::fill]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.fill
  (self : streams.Lane) (now : Std.U64) (window : Std.Usize)
  (again : Std.Usize) :
  Result ((alloc.vec.Vec streams.Message) × streams.Lane)
  := do
  let i ← streams.Lane.flying self
  let room ← lift (core.num.Usize.saturating_sub window i)
  let waiting ← streams.Lane.waiting self
  streams.Lane.fill_loop self now again room waiting (alloc.vec.Vec.new
    streams.Message) 0#usize

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::mark]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.mark
  (self : streams.Lane) («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (flying : Std.Usize) (first : Std.U64) :
  Result streams.Lane
  := do
  let i ←
    alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal
      self.stale
  if i < streams.MARKS
  then
    let (bytes1, words, first1) ←
      streams.get_or (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) (BuiltinCopy
        (Std.Usize × Std.U32 × Std.U64)) self.stale «name» (0#usize, 0#u32,
        first)
    let i1 ← lift (core.num.Usize.saturating_add bytes1 flying)
    let i2 ← lift (core.num.U32.saturating_add words 1#u32)
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) self.stale «name» (i1, i2, first1)
    ok { self with stale := bm }
  else
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U8 ×
        (Array Std.U8 48#usize))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) self.stale «name»
    if b
    then
      let (bytes1, words, first1) ←
        streams.get_or (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
          (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) (BuiltinCopy
          (Std.Usize × Std.U32 × Std.U64)) self.stale «name» (0#usize, 0#u32,
          first)
      let i1 ← lift (core.num.Usize.saturating_add bytes1 flying)
      let i2 ← lift (core.num.U32.saturating_add words 1#u32)
      let (_, bm) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd
          48#usize core.cmp.OrdU8)) self.stale «name» (i1, i2, first1)
      ok { self with stale := bm }
    else ok self

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::drop_one]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.drop_one
  (self : streams.Lane) («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (Bool × streams.Lane)
  := do
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.streams «name»
  match o with
  | none => ok (false, { self with streams := bm })
  | some stream =>
    let b := core.option.Option.is_none stream.open
    if b
    then ok (false, { self with streams := bm })
    else
      let i ← streams.Stream.flying stream
      let (i1, _) := stream.sent
      let self1 ← streams.Lane.mark { self with streams := bm } «name» i i1
      ok (true, self1)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::prune]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.prune_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (now : Std.U64) (peer : P)
  (wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize) Global)
  (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  (iter : core.ops.range.Range Std.Usize) (self : streams.Lane)
  (out : alloc.vec.Vec streams.Message) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × streams.Lane ×
    (alloc.vec.Vec streams.Message)) ((alloc.vec.Vec streams.Message) ×
    streams.Lane))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let t ← corecloneCloneInst.clone peer
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        (Array Std.U8 48#usize))) names i
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (P × (Std.U8 ×
        (Array Std.U8 48#usize)))) (Pair.Insts.CoreCmpOrd corecmpOrdInst
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8))) (Pair.Insts.CoreCmpOrd corecmpOrdInst
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8))) wanted (t, p)
    if b
    then ok (cont (iter1, self, out))
    else
      let p1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
          (Array Std.U8 48#usize))) names i
      let (b1, self1) ← streams.Lane.drop_one self p1
      if b1
      then
        let p2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
            (Array Std.U8 48#usize))) names i
        let out1 ←
          alloc.vec.Vec.push out (streams.Message.Want p2 0#u32 0#u8 0#u8)
        ok (cont (iter1, { self1 with came := now }, out1))
      else ok (cont (iter1, self1, out))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::prune]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.prune_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize) (self : streams.Lane)
  (now : Std.U64) (peer : P)
  (wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize) Global)
  (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  (out : alloc.vec.Vec streams.Message) :
  Result ((alloc.vec.Vec streams.Message) × streams.Lane)
  := do
  loop
    (fun (iter1, self1, out1) => streams.Lane.prune_loop.body
      corecloneCloneInst corecmpOrdInst now peer wanted names iter1 self1 out1)
    (iter, self, out)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::prune]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.prune
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Lane) (now : Std.U64) (peer : P)
  (wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize) Global) :
  Result ((alloc.vec.Vec streams.Message) × streams.Lane)
  := do
  let names ←
    streams.keys (BuiltinClone (Std.U8 × (Array Std.U8 48#usize))) self.streams
  let i := alloc.vec.Vec.len names
  streams.Lane.prune_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i } self now peer wanted names
    (alloc.vec.Vec.new streams.Message)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::want]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.want
  (self : streams.Lane) («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (order : Std.U64) (most : Std.Usize) :
  Result streams.Lane
  := do
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.streams «name»
  let stream ←
    match o with
    | none => streams.Stream.new
    | some stream1 => ok stream1
  let (_, bm1) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) bm «name» { stream with order, most }
  ok { self with streams := bm1 }

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::least]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.least_loop.body
  (i : Std.U64) (now : Std.U64)
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  streams.Stream) (least : Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) streams.Stream) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done least)
  | some p =>
    let (_, stream) := p
    let b ← streams.Stream.due stream i now
    if b
    then
      let least1 ←
        core.cmp.Ord.min.trait_default core.cmp.OrdU64 least stream.leave
      ok (cont (iter1, least1))
    else ok (cont (iter1, least))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::least]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.least_loop
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  streams.Stream) (i : Std.U64) (now : Std.U64) (least : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, least1) => streams.Lane.least_loop.body i now iter1 least1)
    (iter, least)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::least]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.least
  (self : streams.Lane) (now : Std.U64) : Result Std.U64 := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.streams
  streams.Lane.least_loop iter self.wait now core.num.U64.MAX

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::miss]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.miss
  (self : streams.Lane) («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (p : (Std.U64 × Std.U64)) (least : Std.U64) :
  Result (Bool × streams.Lane)
  := do
  let (wait, now) := p
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.streams «name»
  match o with
  | none => let bm := get_mut_back none
            ok (false, { self with streams := bm })
  | some stream =>
    let b ← streams.Stream.due stream wait now
    if b
    then
      let i ← lift (core.num.U32.saturating_add stream.misses 1#u32)
      let bm :=
        get_mut_back (some
          {
            stream
              with
              «open» := none, misses := i, yields := (stream.leave > least)
          })
      ok (true, { self with streams := bm })
    else let bm := get_mut_back o
         ok (false, { self with streams := bm })

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::miss_all]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.miss_all_loop.body
  (now : Std.U64) (least : Std.U64)
  (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  (iter : core.ops.range.Range Std.Usize) (self : streams.Lane)
  (missed : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × streams.Lane ×
    (alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))) ((alloc.vec.Vec (Std.U8
    × (Array Std.U8 48#usize))) × streams.Lane))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (missed, self))
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        (Array Std.U8 48#usize))) names i
    let (b, self1) ← streams.Lane.miss self p (self.wait, now) least
    if b
    then
      let p1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
          (Array Std.U8 48#usize))) names i
      let missed1 ← alloc.vec.Vec.push missed p1
      ok (cont (iter1, self1, missed1))
    else ok (cont (iter1, self1, missed))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::miss_all]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.miss_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : streams.Lane) (now : Std.U64)
  (least : Std.U64) (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  (missed : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result ((alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) × streams.Lane)
  := do
  loop
    (fun (iter1, self1, missed1) => streams.Lane.miss_all_loop.body now least
      names iter1 self1 missed1)
    (iter, self, missed)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::miss_all]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.miss_all
  (self : streams.Lane) (now : Std.U64) :
  Result ((alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) × streams.Lane)
  := do
  let least ← streams.Lane.least self now
  let names ←
    streams.keys (BuiltinClone (Std.U8 × (Array Std.U8 48#usize))) self.streams
  let i := alloc.vec.Vec.len names
  streams.Lane.miss_all_loop { start := 0#usize, «end» := i } self now least
    names (alloc.vec.Vec.new (Std.U8 × (Array Std.U8 48#usize)))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::closed]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.closed
  (self : streams.Lane) («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (Option Std.U64)
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.streams «name»
  match o with
  | none => ok none
  | some stream =>
    let b := core.option.Option.is_none stream.open
    if b
    then let (i, _) := stream.sent
         ok (some i)
    else ok none

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::withdraw]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.withdraw_loop.body
  (missed : Slice (Std.U8 × (Array Std.U8 48#usize)))
  (iter : core.ops.range.Range Std.Usize) (self : streams.Lane)
  (out : alloc.vec.Vec streams.Message) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × streams.Lane ×
    (alloc.vec.Vec streams.Message)) ((alloc.vec.Vec streams.Message) ×
    streams.Lane))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let p ← Slice.index_usize missed i
    let o1 ← streams.Lane.closed self p
    match o1 with
    | none => ok (cont (iter1, self, out))
    | some first =>
      let p1 ← Slice.index_usize missed i
      let self1 ← streams.Lane.mark self p1 0#usize first
      let p2 ← Slice.index_usize missed i
      let out1 ←
        alloc.vec.Vec.push out (streams.Message.Want p2 0#u32 0#u8 0#u8)
      ok (cont (iter1, self1, out1))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::withdraw]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.withdraw_loop
  (iter : core.ops.range.Range Std.Usize) (self : streams.Lane)
  (missed : Slice (Std.U8 × (Array Std.U8 48#usize)))
  (out : alloc.vec.Vec streams.Message) :
  Result ((alloc.vec.Vec streams.Message) × streams.Lane)
  := do
  loop
    (fun (iter1, self1, out1) => streams.Lane.withdraw_loop.body missed iter1
      self1 out1)
    (iter, self, out)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::withdraw]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.withdraw
  (self : streams.Lane) (missed : Slice (Std.U8 × (Array Std.U8 48#usize))) :
  Result ((alloc.vec.Vec streams.Message) × streams.Lane)
  := do
  let i := Slice.len missed
  streams.Lane.withdraw_loop { start := 0#usize, «end» := i } self missed
    (alloc.vec.Vec.new streams.Message)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::oldest]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.oldest_loop.body
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  streams.Stream) (heard : Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × (Array
    Std.U8 48#usize)) streams.Stream) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done heard)
  | some p =>
    let (_, stream) := p
    let b := core.option.Option.is_some stream.open
    if b
    then
      let heard1 ←
        core.cmp.Ord.min.trait_default core.cmp.OrdU64 heard stream.since
      ok (cont (iter1, heard1))
    else ok (cont (iter1, heard))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::oldest]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.oldest_loop
  (iter : alloc.collections.btree.map.Iter (Std.U8 × (Array Std.U8 48#usize))
  streams.Stream) (heard : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, heard1) => streams.Lane.oldest_loop.body iter1 heard1)
    (iter, heard)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::oldest]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.oldest (self : streams.Lane) : Result Std.U64 := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.streams
  streams.Lane.oldest_loop iter self.heard

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::ends]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.ends
  (self : streams.Lane) (busy : Std.U64) : Result Std.U64 := do
  let heard ← streams.Lane.oldest self
  let i ← heard + streams.REFILL
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 busy i
  let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 heard i1
  let due ← i2 + self.wait
  let i3 ← self.ended + self.wait
  let (_, i4) := streams.WAIT
  let i5 ← heard + i4
  let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 i3 i5
  core.cmp.Ord.max.trait_default core.cmp.OrdU64 due i6

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::tick]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.tick
  (self : streams.Lane) (now : Std.U64) (window : Std.Usize) (busy : Std.U64) :
  Result ((alloc.vec.Vec streams.Message) × streams.Lane)
  := do
  let i ← streams.Lane.ends self busy
  if now < i
  then ok (alloc.vec.Vec.new streams.Message, self)
  else
    let (missed, self1) ← streams.Lane.miss_all self now
    let marks ←
      alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal
        self1.stale
    let i1 ← self1.came + self1.wait
    let bm ←
      if i1 <= now
      then
        alloc.collections.btree.map.BTreeMap.clear core.core.clone.CloneGlobal
          self1.stale
      else ok self1.stale
    let b ← alloc.vec.Vec.is_empty Global missed
    if b
    then
      let i2 ←
        alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal bm
      if i2 = marks
      then ok (alloc.vec.Vec.new streams.Message, { self1 with stale := bm })
      else
        let (_, i3) := streams.WAIT
        let i4 ← 2#u64 * self1.wait
        let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 i3 i4
        let i6 ← streams.CHUNK
        let (requests, self2) ←
          streams.Lane.fill
            { self1 with stale := bm, wait := i5, ended := now } now window i6
        let s := alloc.vec.Vec.deref missed
        let (out, self3) ← streams.Lane.withdraw self2 s
        let (out1, _) ← alloc.vec.Vec.append Global out requests
        ok (out1, self3)
    else
      let (_, i2) := streams.WAIT
      let i3 ← 2#u64 * self1.wait
      let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 i2 i3
      let i5 ← streams.CHUNK
      let (requests, self2) ←
        streams.Lane.fill { self1 with stale := bm, wait := i4, ended := now }
          now window i5
      let s := alloc.vec.Vec.deref missed
      let (out, self3) ← streams.Lane.withdraw self2 s
      let (out1, _) ← alloc.vec.Vec.append Global out requests
      ok (out1, self3)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::renew_one]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.renew_one
  (self : streams.Lane) («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (first : Std.U64) (now : Std.U64) :
  Result streams.Lane
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.streams «name»
  match o with
  | none => let bm := get_mut_back none
            ok { self with streams := bm }
  | some stream =>
    let stream1 ← streams.Stream.renew stream first now
    let bm := get_mut_back (some stream1)
    ok { self with streams := bm }

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::renew]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Lane.renew_loop.body
  (first : Std.U64) (now : Std.U64)
  (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize)))
  (iter : core.ops.range.Range Std.Usize) (self : streams.Lane) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × streams.Lane)
    streams.Lane)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        (Array Std.U8 48#usize))) names i
    let self1 ← streams.Lane.renew_one self p first now
    ok (cont (iter1, self1))

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::renew]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Lane.renew_loop
  (iter : core.ops.range.Range Std.Usize) (self : streams.Lane)
  (first : Std.U64) (now : Std.U64)
  (names : alloc.vec.Vec (Std.U8 × (Array Std.U8 48#usize))) :
  Result streams.Lane
  := do
  loop
    (fun (iter1, self1) => streams.Lane.renew_loop.body first now names iter1
      self1)
    (iter, self)

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::renew]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.renew
  (self : streams.Lane) (first : Std.U64) (now : Std.U64) :
  Result streams.Lane
  := do
  let names ←
    streams.keys (BuiltinClone (Std.U8 × (Array Std.U8 48#usize))) self.streams
  let i := alloc.vec.Vec.len names
  streams.Lane.renew_loop { start := 0#usize, «end» := i }
    { self with heard := now } first now names

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::note]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.note
  (self : streams.Lane) (now : Std.U64)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (total : Std.Usize)
  (len : Std.Usize) :
  Result (Bool × streams.Lane)
  := do
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self.stale «name»
  match o with
  | none => ok (false, { self with stale := bm, came := now })
  | some stale =>
    let (i, i1, i2) := stale
    let bytes1 ← lift (core.num.Usize.saturating_sub i len)
    let words ← if total = 0#usize
                then i1 - 1#u32
                else ok i1
    let self1 ←
      streams.Lane.renew { self with stale := bm, came := now } i2 now
    let (self2, gone) ←
      if total = 0#usize
      then ok (self1, decide (words = 0#u32))
      else
        if i > 0#usize
        then
          if bytes1 = 0#usize
          then
            do
            let b ←
              alloc.collections.btree.map.BTreeMap.contains_key
                core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U8
                × (Array Std.U8 48#usize))) (Pair.Insts.CoreCmpOrd
                core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
                core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
                (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self1.streams
                «name»
            ok (self1, ¬ b)
          else ok (self1, false)
        else ok (self1, false)
    if gone
    then ok (true, self2)
    else
      let (_, bm1) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd
          48#usize core.cmp.OrdU8)) self2.stale «name» (bytes1, words, i2)
      ok (false, { self2 with stale := bm1 })

/-- [chain_prepared::streams::{chain_prepared::streams::Lane}::take]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Lane.take
  (self : streams.Lane) (p : (Std.U64 × Std.Usize))
  (p1 : ((Std.U8 × (Array Std.U8 48#usize)) × Bool)) (total : Std.Usize)
  («from» : Std.Usize) (bytes1 : Slice Std.U8) :
  Result (((alloc.vec.Vec streams.Message) × (Option (alloc.vec.Vec Std.U8))) ×
    streams.Lane)
  := do
  let (now, window) := p
  let («name», marked) := p1
  let took ← now - self.heard
  let i := Slice.len bytes1
  let (freed, self1) ← streams.Lane.note self now «name» total i
  if total = 0#usize
  then
    if freed
    then
      let i1 ← streams.CHUNK
      let (v, self2) ← streams.Lane.fill self1 now window i1
      ok ((v, none), self2)
    else ok ((alloc.vec.Vec.new streams.Message, none), self1)
  else
    let (o, bm) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket (Std.U8 × (Array Std.U8 48#usize)))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
        core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self1.streams «name»
    match o with
    | none =>
      let i1 ← streams.CHUNK
      let (v, self2) ←
        streams.Lane.fill { self1 with streams := bm } now window i1
      ok ((v, none), self2)
    | some stream =>
      if stream.done
      then
        let (_, bm1) ←
          alloc.collections.btree.map.BTreeMap.insert
            core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
            (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) bm «name» stream
        ok ((alloc.vec.Vec.new streams.Message, none),
          { self1 with streams := bm1 })
      else
        if «from» >= stream.asked
        then
          let (_, bm1) ←
            alloc.collections.btree.map.BTreeMap.insert
              core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
              (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) bm «name»
              stream
          ok ((alloc.vec.Vec.new streams.Message, none),
            { self1 with streams := bm1 })
        else
          let (first, _) := stream.sent
          let self2 ← streams.Lane.renew { self1 with streams := bm } first now
          let stream1 ← streams.Stream.renew stream first now
          let i1 := alloc.vec.Vec.len stream1.held
          let self3 ←
            if «from» = i1
            then
              do
              let (i2, _) := streams.WAIT
              let i3 ← 2#u64 * took
              let i4 ← i2 + i3
              let i5 ← self2.wait * 3#u64
              let i6 ← i5 / 4#u64
              let i7 ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 i4 i6
              let (_, i8) := streams.WAIT
              let i9 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 i7 i8
              ok { self2 with wait := i9 }
            else ok self2
          let old ←
            alloc.collections.btree.map.BTreeMap.contains_key
              core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U8 ×
              (Array Std.U8 48#usize))) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
              (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8))
              (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd
              48#usize core.cmp.OrdU8)) self3.stale «name»
          let ((again, whole), stream2) ←
            streams.Stream.take stream1 (marked, old) total «from» bytes1
          let (_, bm1) ←
            alloc.collections.btree.map.BTreeMap.insert
              core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd core.cmp.OrdU8
              (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)) self3.streams
              «name» stream2
          let (v, self4) ←
            streams.Lane.fill { self3 with streams := bm1 } now window again
          ok ((v, whole), self4)

/-- [chain_prepared::streams::lane]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.lane (p : (Std.U8 × (Array Std.U8 48#usize))) : Result Std.U8 := do
  let (kind, _) := p
  let i ← lift (~~~ streams.SHARD)
  let i1 ← lift (kind &&& i)
  core.cmp.Ord.max.trait_default core.cmp.OrdU8 i1 streams.BUNDLE

/-- [chain_prepared::streams::join]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.join
  (waiting : Option (Std.U32 × Std.U8 × Std.U8))
  (new : (Std.U32 × Std.U8 × Std.U8)) :
  Result (Std.U32 × Std.U8 × Std.U8)
  := do
  match waiting with
  | none => ok new
  | some t =>
    let («at», count, again) := t
    let (i, i1, i2) := new
    if i1 > 0#u8
    then
      let i3 ← lift (UScalar.cast .Usize «at»)
      let i4 ← lift (core.convert.num.FromUsizeU8.from count)
      let i5 ← streams.CHUNK
      let i6 ← i4 * i5
      let i7 ← i3 + i6
      let i8 ← lift (UScalar.cast .Usize i)
      if i7 = i8
      then
        let i9 ← lift (core.num.U8.saturating_add count i1)
        let i10 ← lift (core.num.U8.saturating_add again i2)
        ok («at», i9, i10)
      else ok new
    else ok new

/-- [chain_prepared::streams::waits]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.waits
  (waiting : Option (Std.U32 × Std.U8 × Std.U8))
  (new : (Std.U32 × Std.U8 × Std.U8)) (drew : Bool) :
  Result (Option (Std.U32 × Std.U8 × Std.U8))
  := do
  let joined ← streams.join waiting new
  if drew
  then
    match waiting with
    | none => ok none
    | some earlier =>
      let b ←
        TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqU32
          core.cmp.PartialEqU8 core.cmp.PartialEqU8 joined new
      if b
      then let (_, _, i) := earlier
           if i > 0#u8
           then ok waiting
           else ok none
      else ok none
  else ok (some joined)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::new]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.new
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) :
  Result (streams.Streams P)
  := do
  let lanes ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (P × Std.U8) streams.Lane
  let served ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (P × (Std.U8 × (Array
      Std.U8 48#usize))) Std.Usize
  let spent ← alloc.collections.btree.map.BTreeMapKVGlobal.new P Std.U64
  let busy ← alloc.collections.btree.map.BTreeMapKVGlobal.new P Std.U64
  let i ← streams.CHUNK
  let i1 ← streams.WINDOW * i
  ok { lanes, served, spent, busy, ticks := 0#u64, window := i1 }

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::prune]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.prune
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) (key : (P × Std.U8))
  (wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize) Global) :
  Result ((alloc.vec.Vec streams.Message) × (streams.Streams P))
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (P × Std.U8)) (Pair.Insts.CoreCmpOrd
      corecmpOrdInst core.cmp.OrdU8) (Pair.Insts.CoreCmpOrd corecmpOrdInst
      core.cmp.OrdU8) self.lanes key
  match o with
  | none =>
    let bm := get_mut_back none
    ok (alloc.vec.Vec.new streams.Message, { self with lanes := bm })
  | some lane =>
    let (t, _) := key
    let (v, lane1) ←
      streams.Lane.prune corecloneCloneInst corecmpOrdInst lane self.ticks t
        wanted
    let bm := get_mut_back (some lane1)
    ok (v, { self with lanes := bm })

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::want]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.want
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) (peer : P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (order : Std.U64)
  (most : Std.Usize) :
  Result (streams.Streams P)
  := do
  let i ← streams.lane «name»
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (P × Std.U8)) (Pair.Insts.CoreCmpOrd
      corecmpOrdInst core.cmp.OrdU8) (Pair.Insts.CoreCmpOrd corecmpOrdInst
      core.cmp.OrdU8) self.lanes (peer, i)
  let lane ← match o with
             | none => streams.Lane.new
             | some lane1 => ok lane1
  let lane1 ← streams.Lane.want lane «name» order most
  let (_, bm1) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd corecmpOrdInst core.cmp.OrdU8) bm (peer, i) lane1
  ok { self with lanes := bm1 }

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::fill]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.fill
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) (key : (P × Std.U8)) :
  Result ((alloc.vec.Vec streams.Message) × (streams.Streams P))
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (P × Std.U8)) (Pair.Insts.CoreCmpOrd
      corecmpOrdInst core.cmp.OrdU8) (Pair.Insts.CoreCmpOrd corecmpOrdInst
      core.cmp.OrdU8) self.lanes key
  match o with
  | none =>
    let bm := get_mut_back none
    ok (alloc.vec.Vec.new streams.Message, { self with lanes := bm })
  | some lane =>
    let i ← streams.CHUNK
    let (v, lane1) ← streams.Lane.fill lane self.ticks self.window i
    let bm := get_mut_back (some lane1)
    ok (v, { self with lanes := bm })

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::keep]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Streams.keep_loop0.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P)
  (wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize) Global)
  (before : alloc.vec.Vec (P × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (self : streams.Streams P) (out : alloc.vec.Vec (P × streams.Message)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (streams.Streams P) ×
    (alloc.vec.Vec (P × streams.Message))) ((streams.Streams P) ×
    (alloc.vec.Vec (P × streams.Message))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (P × Std.U8))
        before i
    let (withdrawn, self1) ←
      streams.Streams.prune corecloneCloneInst corecmpOrdInst self p wanted
    let (t, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (P × Std.U8))
        before i
    let out1 ← streams.address corecloneCloneInst out t withdrawn
    ok (cont (iter1, self1, out1))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::keep]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Streams.keep_loop0
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : streams.Streams P)
  (wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize) Global)
  (before : alloc.vec.Vec (P × Std.U8))
  (out : alloc.vec.Vec (P × streams.Message)) :
  Result ((streams.Streams P) × (alloc.vec.Vec (P × streams.Message)))
  := do
  loop
    (fun (iter1, self1, out1) => streams.Streams.keep_loop0.body
      corecloneCloneInst corecmpOrdInst wanted before iter1 self1 out1)
    (iter, self, out)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::keep]: loop body 1:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Streams.keep_loop1.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P)
  (iter : alloc.collections.btree.map.Iter (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize)) (self : streams.Streams P) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (P × (Std.U8 × (Array
    Std.U8 48#usize))) (Std.U64 × Std.Usize)) × (streams.Streams P))
    (streams.Streams P))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done self)
  | some p =>
    let ((t, p1), bound) := p
    let t1 ← corecloneCloneInst.clone t
    let (i, i1) := bound
    let self1 ←
      streams.Streams.want corecloneCloneInst corecmpOrdInst self t1 p1 i i1
    ok (cont (iter1, self1))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::keep]: loop 1:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Streams.keep_loop1
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P)
  (iter : alloc.collections.btree.map.Iter (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize)) (self : streams.Streams P) :
  Result (streams.Streams P)
  := do
  loop
    (fun (iter1, self1) => streams.Streams.keep_loop1.body corecloneCloneInst
      corecmpOrdInst iter1 self1)
    (iter, self)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::keep]: loop body 2:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Streams.keep_loop2.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (after : alloc.vec.Vec (P × Std.U8))
  (iter : core.ops.range.Range Std.Usize) (self : streams.Streams P)
  (out : alloc.vec.Vec (P × streams.Message)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (streams.Streams P) ×
    (alloc.vec.Vec (P × streams.Message))) ((alloc.vec.Vec (P ×
    streams.Message)) × (streams.Streams P)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (P × Std.U8))
        after i
    let (requests, self1) ←
      streams.Streams.fill corecloneCloneInst corecmpOrdInst self p
    let (t, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (P × Std.U8))
        after i
    let out1 ← streams.address corecloneCloneInst out t requests
    ok (cont (iter1, self1, out1))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::keep]: loop 2:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Streams.keep_loop2
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : streams.Streams P) (out : alloc.vec.Vec (P × streams.Message))
  (after : alloc.vec.Vec (P × Std.U8)) :
  Result ((alloc.vec.Vec (P × streams.Message)) × (streams.Streams P))
  := do
  loop
    (fun (iter1, self1, out1) => streams.Streams.keep_loop2.body
      corecloneCloneInst corecmpOrdInst after iter1 self1 out1)
    (iter, self, out)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::keep]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.keep
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P)
  (wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
  48#usize))) (Std.U64 × Std.Usize) Global) :
  Result ((alloc.vec.Vec (P × streams.Message)) × (streams.Streams P))
  := do
  let before ← streams.keys (BuiltinClone (P × Std.U8)) self.lanes
  let i := alloc.vec.Vec.len before
  let (self1, out) ←
    streams.Streams.keep_loop0 corecloneCloneInst corecmpOrdInst
      { start := 0#usize, «end» := i } self wanted before (alloc.vec.Vec.new (P
      × streams.Message))
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      wanted
  let self2 ←
    streams.Streams.keep_loop1 corecloneCloneInst corecmpOrdInst iter self1
  let after ← streams.keys (BuiltinClone (P × Std.U8)) self2.lanes
  let i1 := alloc.vec.Vec.len after
  streams.Streams.keep_loop2 corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i1 } self2 out after

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::repeat]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.repeat
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) (key : (P × Std.U8)) :
  Result ((alloc.vec.Vec streams.Message) × (streams.Streams P))
  := do
  let (t, _) := key
  let busy ←
    streams.get_or corecmpOrdInst core.marker.CopyU64 self.busy t 0#u64
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (P × Std.U8)) (Pair.Insts.CoreCmpOrd
      corecmpOrdInst core.cmp.OrdU8) (Pair.Insts.CoreCmpOrd corecmpOrdInst
      core.cmp.OrdU8) self.lanes key
  match o with
  | none =>
    let bm := get_mut_back none
    ok (alloc.vec.Vec.new streams.Message, { self with lanes := bm })
  | some lane =>
    let (v, lane1) ← streams.Lane.tick lane self.ticks self.window busy
    let bm := get_mut_back (some lane1)
    ok (v, { self with lanes := bm })

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::tick]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Streams.tick_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (lanes : alloc.vec.Vec (P × Std.U8))
  (iter : core.ops.range.Range Std.Usize) (self : streams.Streams P)
  (out : alloc.vec.Vec (P × streams.Message)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (streams.Streams P) ×
    (alloc.vec.Vec (P × streams.Message))) ((alloc.vec.Vec (P ×
    streams.Message)) × (streams.Streams P)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (P × Std.U8))
        lanes i
    let (requests, self1) ←
      streams.Streams.repeat corecloneCloneInst corecmpOrdInst self p
    let (t, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (P × Std.U8))
        lanes i
    let out1 ← streams.address corecloneCloneInst out t requests
    ok (cont (iter1, self1, out1))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::tick]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Streams.tick_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (iter : core.ops.range.Range Std.Usize)
  (self : streams.Streams P) (lanes : alloc.vec.Vec (P × Std.U8))
  (out : alloc.vec.Vec (P × streams.Message)) :
  Result ((alloc.vec.Vec (P × streams.Message)) × (streams.Streams P))
  := do
  loop
    (fun (iter1, self1, out1) => streams.Streams.tick_loop.body
      corecloneCloneInst corecmpOrdInst lanes iter1 self1 out1)
    (iter, self, out)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::tick]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.tick
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) :
  Result ((alloc.vec.Vec (P × streams.Message)) × (streams.Streams P))
  := do
  let i ← self.ticks + 1#u64
  let lanes ← streams.keys (BuiltinClone (P × Std.U8)) self.lanes
  let i1 := alloc.vec.Vec.len lanes
  streams.Streams.tick_loop corecloneCloneInst corecmpOrdInst
    { start := 0#usize, «end» := i1 } { self with ticks := i } lanes
    (alloc.vec.Vec.new (P × streams.Message))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::take]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.take
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) (peer : P)
  (p : (Std.U8 × (Array Std.U8 48#usize))) (total : Std.Usize)
  («from» : Std.Usize) (bytes1 : Slice Std.U8) :
  Result (((alloc.vec.Vec streams.Message) × (Option (alloc.vec.Vec Std.U8))) ×
    (streams.Streams P))
  := do
  let (kind, digest) := p
  let i ← lift (~~~ streams.AGAIN)
  let i1 ← lift (kind &&& i)
  let t ← corecloneCloneInst.clone peer
  let i2 ← streams.lane (i1, digest)
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (P × Std.U8)) (Pair.Insts.CoreCmpOrd
      corecmpOrdInst core.cmp.OrdU8) (Pair.Insts.CoreCmpOrd corecmpOrdInst
      core.cmp.OrdU8) self.lanes (t, i2)
  match o with
  | none =>
    ok ((alloc.vec.Vec.new streams.Message, none), { self with lanes := bm })
  | some lane =>
    let t1 ← corecloneCloneInst.clone peer
    let (_, bm1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        corecmpOrdInst self.busy t1 self.ticks
    let i3 ← lift (kind &&& streams.AGAIN)
    let (taken, lane1) ←
      streams.Lane.take lane (self.ticks, self.window) ((i1, digest), i3 !=
        0#u8) total «from» bytes1
    let (_, bm2) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        (Pair.Insts.CoreCmpOrd corecmpOrdInst core.cmp.OrdU8) bm (t, i2) lane1
    ok (taken, { self with lanes := bm2, busy := bm1 })

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::mark]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.mark
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) (peer : P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result Std.Usize
  := do
  let t ← corecloneCloneInst.clone peer
  streams.get_or (Pair.Insts.CoreCmpOrd corecmpOrdInst (Pair.Insts.CoreCmpOrd
    core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)))
    core.marker.CopyUsize self.served (t, «name») 0#usize

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::due]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.due
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) (peer : P)
  («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (waiting : Option (Std.U32 × Std.U8 × Std.U8))
  (new : (Std.U32 × Std.U8 × Std.U8)) :
  Result (Std.U32 × Std.U8 × Std.U8)
  := do
  match waiting with
  | none => ok new
  | some earlier =>
    let (i, _, _) := earlier
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ←
      streams.Streams.mark corecloneCloneInst corecmpOrdInst self peer «name»
    if i1 >= i2
    then streams.join waiting new
    else ok new

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::earned]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.earned
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) :
  Result Std.U64
  := do
  let i ← streams.CHUNK
  let i1 ← streams.WINDOW * i
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← self.ticks * i2
  i3 / streams.REFILL

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::serve]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Streams.serve_loop.body
  (bytes1 : bytes.bytes.Bytes) (earned : Std.U64)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (again : Std.U8)
  (mark : Std.Usize) (spent : Std.U64) (out : alloc.vec.Vec streams.Message)
  («at» : Std.Usize) (left : Std.Usize) :
  Result (ControlFlow ((Std.U8 × (Array Std.U8 48#usize)) × Std.U8 × Std.Usize
    × Std.U64 × (alloc.vec.Vec streams.Message) × Std.Usize × Std.Usize)
    ((Std.U8 × (Array Std.U8 48#usize)) × Std.Usize × Std.U64 × (alloc.vec.Vec
    streams.Message)))
  := do
  if left > 0#usize
  then
    let i ← bytes.bytes.Bytes.len bytes1
    if «at» < i
    then
      let i1 ← bytes.bytes.Bytes.len bytes1
      let i2 ← streams.CHUNK
      let i3 ← «at» + i2
      let «to» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i3
      let i4 ← «to» - «at»
      let i5 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i4 1024#usize
      let cost ← lift (UScalar.cast .U64 i5)
      let (name1, again1, mark1, spent1, out1) ←
        if «at» >= mark
        then
          do
          let mark2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize mark «to»
          let i6 ← bytes.bytes.Bytes.len bytes1
          let i7 ← lift (UScalar.cast .U32 i6)
          let i8 ← lift (UScalar.cast .U32 «at»)
          let b ←
            bytes.bytes.Bytes.slice
              (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize)
              bytes1 { start := «at», «end» := «to» }
          let out2 ←
            alloc.vec.Vec.push out (streams.Message.Chunk «name» i7 i8 b)
          ok («name», again, mark2, spent, out2)
        else
          if again > 0#u8
          then
            do
            let i6 ← spent + cost
            let i7 ← streams.SAVED
            let i8 ← earned + i7
            if i6 <= i8
            then
              let (kind, a) := «name»
              let again2 ← again - 1#u8
              let spent2 ← spent + cost
              let kind1 ← lift (kind ||| streams.AGAIN)
              let mark2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize mark «to»
              let i9 ← bytes.bytes.Bytes.len bytes1
              let i10 ← lift (UScalar.cast .U32 i9)
              let i11 ← lift (UScalar.cast .U32 «at»)
              let b ←
                bytes.bytes.Bytes.slice
                  (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds
                  Std.Usize) bytes1 { start := «at», «end» := «to» }
              let out2 ←
                alloc.vec.Vec.push out (streams.Message.Chunk (kind1, a) i10
                  i11 b)
              ok («name», again2, mark2, spent2, out2)
            else ok («name», again, mark, spent, out)
          else ok («name», again, mark, spent, out)
      let i6 ← streams.CHUNK
      let at1 ← «at» + i6
      let left1 ← left - 1#usize
      ok (cont (name1, again1, mark1, spent1, out1, at1, left1))
    else ok (done («name», mark, spent, out))
  else ok (done («name», mark, spent, out))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::serve]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Streams.serve_loop
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (bytes1 : bytes.bytes.Bytes)
  (again : Std.U8) (earned : Std.U64) (mark : Std.Usize) (spent : Std.U64)
  (out : alloc.vec.Vec streams.Message) («at» : Std.Usize) (left : Std.Usize) :
  Result ((Std.U8 × (Array Std.U8 48#usize)) × Std.Usize × Std.U64 ×
    (alloc.vec.Vec streams.Message))
  := do
  loop
    (fun (name1, again1, mark1, spent1, out1, at1, left1) =>
      streams.Streams.serve_loop.body bytes1 earned name1 again1 mark1 spent1
      out1 at1 left1)
    («name», again, mark, spent, out, «at», left)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::serve]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.serve
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) (peer : P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) (bytes1 : bytes.bytes.Bytes)
  (t : (Std.U32 × Std.U8 × Std.U8)) :
  Result ((alloc.vec.Vec streams.Message) × (streams.Streams P))
  := do
  let («from», count, again) := t
  let earned ← streams.Streams.earned corecloneCloneInst corecmpOrdInst self
  let mark ←
    streams.Streams.mark corecloneCloneInst corecmpOrdInst self peer «name»
  let i ←
    streams.get_or corecmpOrdInst core.marker.CopyU64 self.spent peer 0#u64
  let spent ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 earned i
  let «at» ← lift (UScalar.cast .Usize «from»)
  let i1 ← lift (core.convert.num.FromUsizeU8.from count)
  let left ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize streams.WINDOW i1
  let (name1, mark1, spent1, out) ←
    streams.Streams.serve_loop «name» bytes1 again earned mark spent
      (alloc.vec.Vec.new streams.Message) «at» left
  let t1 ← corecloneCloneInst.clone peer
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd corecmpOrdInst (Pair.Insts.CoreCmpOrd
      core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)))
      self.served (t1, name1) mark1
  let t2 ← corecloneCloneInst.clone peer
  let (_, bm1) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      corecmpOrdInst self.spent t2 spent1
  ok (out, { self with served := bm, spent := bm1 })

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::forget]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Streams.forget_loop.body
  {P : Type} {T1 : Type} (corecloneCloneInst : core.clone.Clone P)
  (coreopsfunctionFnT1TuplePairU8ArrayU848BoolInst : core.ops.function.Fn T1
  (Std.U8 × (Array Std.U8 48#usize)) Bool) (held : T1)
  (iter : alloc.collections.btree.map.Iter (P × (Std.U8 × (Array Std.U8
  48#usize))) Std.Usize)
  (gone : alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (P × (Std.U8 × (Array
    Std.U8 48#usize))) Std.Usize) × (alloc.vec.Vec (P × (Std.U8 × (Array Std.U8
    48#usize))))) (alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done gone)
  | some p =>
    let ((t, (i, a)), _) := p
    let i1 ← lift (~~~ streams.SHARD)
    let i2 ← lift (i &&& i1)
    let b ← coreopsfunctionFnT1TuplePairU8ArrayU848BoolInst.call held (i2, a)
    if b
    then ok (cont (iter1, gone))
    else
      let t1 ← corecloneCloneInst.clone t
      let gone1 ← alloc.vec.Vec.push gone (t1, (i, a))
      ok (cont (iter1, gone1))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::forget]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Streams.forget_loop
  {P : Type} {T1 : Type} (corecloneCloneInst : core.clone.Clone P)
  (coreopsfunctionFnT1TuplePairU8ArrayU848BoolInst : core.ops.function.Fn T1
  (Std.U8 × (Array Std.U8 48#usize)) Bool)
  (iter : alloc.collections.btree.map.Iter (P × (Std.U8 × (Array Std.U8
  48#usize))) Std.Usize) (held : T1)
  (gone : alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)))) :
  Result (alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize))))
  := do
  loop
    (fun (iter1, gone1) => streams.Streams.forget_loop.body corecloneCloneInst
      coreopsfunctionFnT1TuplePairU8ArrayU848BoolInst held iter1 gone1)
    (iter, gone)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::forget]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.forget
  {P : Type} {T1 : Type} (corecloneCloneInst : core.clone.Clone P)
  (corecmpOrdInst : core.cmp.Ord P)
  (coreopsfunctionFnT1TuplePairU8ArrayU848BoolInst : core.ops.function.Fn T1
  (Std.U8 × (Array Std.U8 48#usize)) Bool) (self : streams.Streams P)
  (held : T1) :
  Result (streams.Streams P)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.served
  let gone ←
    streams.Streams.forget_loop corecloneCloneInst
      coreopsfunctionFnT1TuplePairU8ArrayU848BoolInst iter held
      (alloc.vec.Vec.new (P × (Std.U8 × (Array Std.U8 48#usize))))
  let s := alloc.vec.Vec.deref gone
  let bm ←
    streams.remove_all (Pair.Insts.CoreCmpOrd corecmpOrdInst
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) self.served s
  ok { self with served := bm }

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::renew]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Streams.renew_loop.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (iter : alloc.collections.btree.map.Iter (P × (Std.U8 × (Array Std.U8
  48#usize))) Std.Usize)
  (gone : alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (P × (Std.U8 × (Array
    Std.U8 48#usize))) Std.Usize) × (alloc.vec.Vec (P × (Std.U8 × (Array Std.U8
    48#usize))))) (alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)))))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done gone)
  | some p =>
    let ((t, p1), _) := p
    let b ←
      Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU8
        (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8) p1
        «name»
    if b
    then
      let t1 ← corecloneCloneInst.clone t
      let gone1 ← alloc.vec.Vec.push gone (t1, p1)
      ok (cont (iter1, gone1))
    else ok (cont (iter1, gone))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::renew]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Streams.renew_loop
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  (iter : alloc.collections.btree.map.Iter (P × (Std.U8 × (Array Std.U8
  48#usize))) Std.Usize) («name» : (Std.U8 × (Array Std.U8 48#usize)))
  (gone : alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)))) :
  Result (alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize))))
  := do
  loop
    (fun (iter1, gone1) => streams.Streams.renew_loop.body corecloneCloneInst
      «name» iter1 gone1)
    (iter, gone)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::renew]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.renew
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P)
  («name» : (Std.U8 × (Array Std.U8 48#usize))) :
  Result (streams.Streams P)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.served
  let gone ←
    streams.Streams.renew_loop corecloneCloneInst iter «name»
      (alloc.vec.Vec.new (P × (Std.U8 × (Array Std.U8 48#usize))))
  let s := alloc.vec.Vec.deref gone
  let bm ←
    streams.remove_all (Pair.Insts.CoreCmpOrd corecmpOrdInst
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 (Array.Insts.CoreCmpOrd 48#usize
      core.cmp.OrdU8))) self.served s
  ok { self with served := bm }

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::close]: loop body 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Streams.close_loop0.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  (iter : alloc.collections.btree.map.Iter (P × Std.U8) streams.Lane)
  (idle : alloc.vec.Vec (P × Std.U8)) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (P × Std.U8)
    streams.Lane) × (alloc.vec.Vec (P × Std.U8))) (alloc.vec.Vec (P × Std.U8)))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done idle)
  | some p =>
    let (key, lane) := p
    let b ←
      alloc.collections.btree.map.BTreeMap.is_empty core.core.clone.CloneGlobal
        lane.streams
    if b
    then
      let (t, i) := key
      let t1 ← corecloneCloneInst.clone t
      let idle1 ← alloc.vec.Vec.push idle (t1, i)
      ok (cont (iter1, idle1))
    else ok (cont (iter1, idle))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::close]: loop 0:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Streams.close_loop0
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  (iter : alloc.collections.btree.map.Iter (P × Std.U8) streams.Lane)
  (idle : alloc.vec.Vec (P × Std.U8)) :
  Result (alloc.vec.Vec (P × Std.U8))
  := do
  loop
    (fun (iter1, idle1) => streams.Streams.close_loop0.body corecloneCloneInst
      iter1 idle1)
    (iter, idle)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::close]: loop body 1:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.streams.Streams.close_loop1.body
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (earned : Std.U64)
  (iter : alloc.collections.btree.map.Iter P Std.U64) (paid : alloc.vec.Vec P)
  :
  Result (ControlFlow ((alloc.collections.btree.map.Iter P Std.U64) ×
    (alloc.vec.Vec P)) (alloc.vec.Vec P))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done paid)
  | some p =>
    let (peer, spent) := p
    if spent <= earned
    then
      let t ← corecloneCloneInst.clone peer
      let paid1 ← alloc.vec.Vec.push paid t
      ok (cont (iter1, paid1))
    else ok (cont (iter1, paid))

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::close]: loop 1:
    Source: 'prepared/src/streams.rs' -/
@[rust_loop]
def _root_.chain_prepared.streams.Streams.close_loop1
  {P : Type} (corecloneCloneInst : core.clone.Clone P)
  (iter : alloc.collections.btree.map.Iter P Std.U64) (earned : Std.U64)
  (paid : alloc.vec.Vec P) :
  Result (alloc.vec.Vec P)
  := do
  loop
    (fun (iter1, paid1) => streams.Streams.close_loop1.body corecloneCloneInst
      earned iter1 paid1)
    (iter, paid)

/-- [chain_prepared::streams::{chain_prepared::streams::Streams<P>}::close]:
    Source: 'prepared/src/streams.rs' -/
def _root_.chain_prepared.streams.Streams.close
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : streams.Streams P) :
  Result (streams.Streams P)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.lanes
  let idle ←
    streams.Streams.close_loop0 corecloneCloneInst iter (alloc.vec.Vec.new (P ×
      Std.U8))
  let s := alloc.vec.Vec.deref idle
  let bm ←
    streams.remove_all (Pair.Insts.CoreCmpOrd corecmpOrdInst core.cmp.OrdU8)
      self.lanes s
  let bm1 ←
    alloc.collections.btree.map.BTreeMap.clear core.core.clone.CloneGlobal
      self.busy
  let earned ←
    streams.Streams.earned corecloneCloneInst corecmpOrdInst
      { self with lanes := bm, busy := bm1 }
  let iter1 ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.spent
  let paid ←
    streams.Streams.close_loop1 corecloneCloneInst iter1 earned
      (alloc.vec.Vec.new P)
  let s1 := alloc.vec.Vec.deref paid
  let bm2 ← streams.remove_all corecmpOrdInst self.spent s1
  ok { self with lanes := bm, spent := bm2, busy := bm1 }

end chain_prepared
