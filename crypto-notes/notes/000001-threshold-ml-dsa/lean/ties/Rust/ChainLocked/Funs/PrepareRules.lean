-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.CoreSrcBorrow
import Rust.ChainLocked.Funs.CoreSrcSliceCmp
import Rust.ChainLocked.Funs.Judge
import Rust.ChainLocked.Funs.PrepareWire
import Rust.ChainLocked.Funs.ZeroizeSrcLib
import Rust.Std.Extra.BTreeSet
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::prepare::rules::KEPT]
    Source: 'locked/src/prepare/rules.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.rules.KEPT : Std.Usize := 2#usize

/-- [chain_locked::prepare::rules::coordinator]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.coordinator
  (epoch : Std.U64) (attempt : Std.Usize) (n : Std.Usize) :
  Result Std.Usize
  := do
  let i ← lift (UScalar.cast .U64 n)
  let i1 ← epoch % i
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← i2 + attempt
  i3 % n

/-- [chain_locked::prepare::rules::name]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.name
  (epoch : Std.U64) (tab : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U64.to_be_bytes epoch)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice tab)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Plan}::due]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Plan.due
  (self : prepare.rules.Plan) (now : Std.U64) (patience : Std.U64) :
  Result Std.Usize
  := do
  let i ← lift (core.num.U64.saturating_sub now self.began)
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 patience 1#u64
  let waited ← i / i1
  let i2 ← lift (UScalar.cast .Usize waited)
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 g.setting.f

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Plan}::record]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Plan.record
  (self : prepare.rules.Plan) (tab : Array Std.U8 64#usize) :
  Result prepare.rules.Plan
  := do
  ok { self with tried := core.num.Usize.MAX, recorded := (some tab) }

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Plan}::keeps]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Plan.keeps
  (self : prepare.rules.Plan) (tab : Array Std.U8 64#usize) : Result Bool := do
  match self.recorded with
  | none => ok true
  | some recorded =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 recorded tab

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Plan}::card]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Plan.card
  {C : Type} (extChecksInst : ext.Checks C) (self : prepare.rules.Plan)
  (checks : C) («from» : Std.Usize) (bytes1 : Slice Std.U8) :
  Result (Bool × prepare.rules.Plan)
  := do
  let (b, bs) ←
    alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
      core.cmp.OrdUsize self.carded «from»
  if b
  then
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let r ← freshet.card.Carded.read g.setting bytes1
    match r with
    | core.result.Result.Ok p =>
      let (carded, «at») := p
      let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.shape
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 carded.terms.keys
      let t ← freshet.prepare.shape.Shape.terms s v
      let v1 ← freshet.table.Terms.encode t
      let v2 ← freshet.table.Terms.encode carded.terms
      let asked ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v1 v2
      let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let body ← freshet.card.statement g1.members carded.tab carded.terms
      if asked
      then
        let s1 := alloc.vec.Vec.deref body
        let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
            { start := «at» }
        let b1 ← extChecksInst.count checks s1 g2.setting.t s2
        ok (b1, { self with carded := bs })
      else ok (false, { self with carded := bs })
    | core.result.Result.Err _ => ok (false, { self with carded := bs })
  else ok (false, { self with carded := bs })

/-- [chain_locked::prepare::rules::key]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.key
  («from» : Std.Usize) (kind : Std.U8) (about : Std.U8) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 «from»)
  let i1 ← 65536#u64 * i
  let i2 ← lift (core.convert.num.FromU64U8.from kind)
  let i3 ← 256#u64 * i2
  let i4 ← i1 + i3
  let i5 ← lift (core.convert.num.FromU64U8.from about)
  i4 + i5

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::new]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Gate.new
  (head : prepare.wire.Head) (coordinator : Std.Usize) :
  Result prepare.rules.Gate
  := do
  let bs ← alloc.collections.btree.set.BTreeSetTGlobal.new Std.U64
  let bs1 ← alloc.collections.btree.set.BTreeSetTGlobal.new Std.U64
  ok { head, coordinator, seen := bs, asked := bs1 }

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::each_member]: loop body 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.rules.Gate.each_member_loop.body
  («to» : Slice Std.Usize) (kind : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : prepare.rules.Gate) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prepare.rules.Gate)
    prepare.rules.Gate)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ← Slice.index_usize «to» k
    let i1 ← prepare.rules.key i kind 0#u8
    let (_, bs) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 self.asked i1
    ok (cont (iter1, { self with asked := bs }))

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::each_member]: loop 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.rules.Gate.each_member_loop
  (iter : core.ops.range.Range Std.Usize) (self : prepare.rules.Gate)
  («to» : Slice Std.Usize) (kind : Std.U8) :
  Result prepare.rules.Gate
  := do
  loop
    (fun (iter1, self1) => prepare.rules.Gate.each_member_loop.body «to» kind
      iter1 self1)
    (iter, self)

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::each_member]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Gate.each_member
  (self : prepare.rules.Gate) («to» : Slice Std.Usize) (kind : Std.U8) :
  Result prepare.rules.Gate
  := do
  let i := Slice.len «to»
  prepare.rules.Gate.each_member_loop { start := 0#usize, «end» := i } self
    «to» kind

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::each_parcel]: loop body 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.rules.Gate.each_parcel_loop.body
  («to» : Std.Usize) (kind : Std.U8) (named : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : prepare.rules.Gate) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prepare.rules.Gate)
    prepare.rules.Gate)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ← Slice.index_usize named k
    let i1 ← prepare.rules.key «to» kind i
    let (_, bs) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 self.asked i1
    ok (cont (iter1, { self with asked := bs }))

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::each_parcel]: loop 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.rules.Gate.each_parcel_loop
  (iter : core.ops.range.Range Std.Usize) (self : prepare.rules.Gate)
  («to» : Std.Usize) (kind : Std.U8) (named : Slice Std.U8) :
  Result prepare.rules.Gate
  := do
  loop
    (fun (iter1, self1) => prepare.rules.Gate.each_parcel_loop.body «to» kind
      named iter1 self1)
    (iter, self)

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::each_parcel]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Gate.each_parcel
  (self : prepare.rules.Gate) («to» : Std.Usize) (kind : Std.U8)
  (named : Slice Std.U8) :
  Result prepare.rules.Gate
  := do
  let i := Slice.len named
  prepare.rules.Gate.each_parcel_loop { start := 0#usize, «end» := i } self
    «to» kind named

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::ask]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Gate.ask
  (self : prepare.rules.Gate) («to» : Slice Std.Usize) (kind : Std.U8)
  (body : Slice Std.U8) :
  Result prepare.rules.Gate
  := do
  if kind = prepare.wire.FETCH
  then
    let i ← Slice.index_usize «to» 0#usize
    let i1 ← prepare.wire.SUPPLY
    prepare.rules.Gate.each_parcel self i i1 body
  else
    if kind < prepare.wire.FETCH
    then
      let i ← prepare.wire.REPLY + kind
      prepare.rules.Gate.each_member self «to» i
    else
      let i ← prepare.wire.REPLY + prepare.wire.LIST
      if kind = i
      then
        let i1 ← Slice.index_usize «to» 0#usize
        prepare.rules.Gate.each_parcel self i1 prepare.wire.RELAY body
      else ok self

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::see]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Gate.see
  (self : prepare.rules.Gate) («from» : Std.Usize) (head : prepare.wire.Head) :
  Result prepare.rules.Gate
  := do
  let i ← prepare.rules.key «from» head.kind head.about
  let (_, bs) ←
    alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
      core.cmp.OrdU64 self.seen i
  ok { self with seen := bs }

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Gate}::wants]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Gate.wants
  (self : prepare.rules.Gate) («from» : Std.Usize) (head : prepare.wire.Head) :
  Result Bool
  := do
  let key ← prepare.rules.key «from» head.kind head.about
  let b ←
    alloc.collections.btree.set.BTreeSet.contains core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
      self.seen key
  if b
  then ok false
  else
    if head.kind = prepare.wire.RELAY
    then
      alloc.collections.btree.set.BTreeSet.contains core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
        self.asked key
    else
      if head.kind >= prepare.wire.REPLY
      then
        if head.kind < prepare.wire.PARCEL
        then
          alloc.collections.btree.set.BTreeSet.contains
            core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U64)
            core.cmp.OrdU64 core.cmp.OrdU64 self.asked key
        else
          if head.kind = prepare.wire.PARCEL
          then ok (head.about = 0#u8)
          else
            if head.kind = prepare.wire.COLUMN
            then ok (head.about = 0#u8)
            else
              if head.kind < prepare.wire.REPLY
              then
                if head.about = 0#u8
                then ok («from» = self.coordinator)
                else ok false
              else ok false
      else
        if head.kind = prepare.wire.PARCEL
        then ok (head.about = 0#u8)
        else
          if head.kind = prepare.wire.COLUMN
          then ok (head.about = 0#u8)
          else
            if head.kind < prepare.wire.REPLY
            then
              if head.about = 0#u8
              then ok («from» = self.coordinator)
              else ok false
            else ok false

/-- [chain_locked::prepare::rules::{impl core::clone::Clone for chain_locked::prepare::rules::Route}::clone]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Route.Insts.CoreCloneClone.clone
  (self : prepare.rules.Route) : Result prepare.rules.Route := do
  ok self

/-- Trait implementation: [chain_locked::prepare::rules::{impl core::clone::Clone for chain_locked::prepare::rules::Route}]
    Source: 'locked/src/prepare/rules.rs' -/
@[reducible]
def _root_.chain_locked.prepare.rules.Route.Insts.CoreCloneClone : core.clone.Clone
  prepare.rules.Route := {
  clone := prepare.rules.Route.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_locked::prepare::rules::{impl core::marker::Copy for chain_locked::prepare::rules::Route}]
    Source: 'locked/src/prepare/rules.rs' -/
@[reducible]
def _root_.chain_locked.prepare.rules.Route.Insts.CoreMarkerCopy : core.marker.Copy
  prepare.rules.Route := {
  cloneInst := prepare.rules.Route.Insts.CoreCloneClone
}

/-- Trait implementation: [chain_locked::prepare::rules::{impl core::marker::StructuralPartialEq for chain_locked::prepare::rules::Route}]
    Source: 'locked/src/prepare/rules.rs' -/
@[reducible]
def _root_.chain_locked.prepare.rules.Route.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq prepare.rules.Route := {
}

/-- [chain_locked::prepare::rules::{impl core::cmp::PartialEq<chain_locked::prepare::rules::Route> for chain_locked::prepare::rules::Route}::eq]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Route.Insts.CoreCmpPartialEqRoute.eq
  (self : prepare.rules.Route) (other : prepare.rules.Route) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [chain_locked::prepare::rules::{impl core::cmp::PartialEq<chain_locked::prepare::rules::Route> for chain_locked::prepare::rules::Route}]
    Source: 'locked/src/prepare/rules.rs' -/
@[reducible]
impl_def prepare.rules.Route.Insts.CoreCmpPartialEqRoute : core.cmp.PartialEq
  prepare.rules.Route prepare.rules.Route := {
  eq := prepare.rules.Route.Insts.CoreCmpPartialEqRoute.eq
  ne := core.cmp.PartialEq.ne.trait_default
    prepare.rules.Route.Insts.CoreCmpPartialEqRoute
}

/-- [chain_locked::prepare::rules::{impl core::cmp::Eq for chain_locked::prepare::rules::Route}::assert_fields_are_eq]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Route.Insts.CoreCmpEq.assert_fields_are_eq
  (self : prepare.rules.Route) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_locked::prepare::rules::{impl core::cmp::Eq for chain_locked::prepare::rules::Route}]
    Source: 'locked/src/prepare/rules.rs' -/
@[reducible]
def _root_.chain_locked.prepare.rules.Route.Insts.CoreCmpEq : core.cmp.Eq prepare.rules.Route := {
  partialEqInst := prepare.rules.Route.Insts.CoreCmpPartialEqRoute
  assert_fields_are_eq :=
    prepare.rules.Route.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_locked::prepare::rules::planned]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.planned
  (plan : Option prepare.rules.Plan) (head : prepare.wire.Head) :
  Result (Option prepare.rules.Plan)
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch plan
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 val.term
        head.term
    if b
    then if val.epoch = head.epoch
         then ok (some val)
         else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      prepare.rules.Plan residual

/-- [chain_locked::prepare::rules::running]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.running
  (gate : Option prepare.rules.Gate) (head : prepare.wire.Head) :
  Result (Option prepare.rules.Gate)
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch gate
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      prepare.wire.Head.Insts.CoreCmpPartialEqHead.eq val.head
        { head with kind := 0#u8, about := 0#u8 }
    if b
    then ok (some val)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      prepare.rules.Gate residual

/-- [chain_locked::prepare::rules::invited]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.invited
  (plan : Option prepare.rules.Plan) (attempt : Std.Usize) (refused : Bool)
  (now : Std.U64) (patience : Std.U64) :
  Result prepare.rules.Route
  := do
  match plan with
  | none => ok prepare.rules.Route.Early
  | some plan1 =>
    if attempt < plan1.tried
    then ok prepare.rules.Route.Drop
    else
      if refused
      then ok prepare.rules.Route.Drop
      else
        let i ← prepare.rules.Plan.due plan1 now patience
        if attempt <= i
        then ok prepare.rules.Route.Begin
        else ok prepare.rules.Route.Early

/-- [chain_locked::prepare::rules::wanted]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.wanted
  (plan : prepare.rules.Plan) (gate : Option prepare.rules.Gate)
  («from» : Std.Usize) (head : prepare.wire.Head) :
  Result Bool
  := do
  if head.kind = prepare.wire.CARD
  then
    if head.about = 0#u8
    then
      let b ←
        alloc.collections.btree.set.BTreeSet.contains
          core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.Usize)
          core.cmp.OrdUsize core.cmp.OrdUsize plan.carded «from»
      ok (¬ b)
    else ok false
  else
    match gate with
    | none => ok false
    | some gate1 => prepare.rules.Gate.wants gate1 «from» head

/-- [chain_locked::prepare::rules::route]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.route
  (plan : Option prepare.rules.Plan) (gate : Option prepare.rules.Gate)
  (p : ((Option Std.Usize) × Std.Usize)) (head : prepare.wire.Head)
  (total : Std.Usize) (carded : Bool) (p1 : (Std.U64 × Std.U64)) :
  Result prepare.rules.Route
  := do
  let («from», peers) := p
  let (now, patience) := p1
  match «from» with
  | none =>
    let early : Bool ←
      if head.kind = prepare.wire.INVITE
      then ok (total <= nilas.suite.SIG_LEN)
      else
        if head.kind = prepare.wire.RETIRE
        then ok (total <= nilas.suite.SIG_LEN)
        else ok false
    if early
    then ok prepare.rules.Route.Early
    else ok prepare.rules.Route.Drop
  | some from1 =>
    if head.kind = prepare.wire.RETIRE
    then
      if total = nilas.suite.SIG_LEN
      then ok prepare.rules.Route.Call
      else
        let plan1 ← prepare.rules.planned plan head
        let gate1 ← prepare.rules.running gate head
        if head.kind = prepare.wire.INVITE
        then
          let b := core.option.Option.is_none gate1
          if b
          then
            if total = 0#usize
            then
              let attempt ←
                lift (core.convert.num.FromUsizeU8.from head.attempt)
              let i ← prepare.rules.coordinator head.epoch attempt peers
              let carded1 ← if from1 = i
                            then ok carded
                            else ok true
              prepare.rules.invited plan1 attempt carded1 now patience
            else
              match plan1 with
              | none => ok prepare.rules.Route.Drop
              | some plan2 =>
                let g ←
                  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                    plan2.group
                let s ←
                  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                    plan2.shape
                let i ← prepare.wire.longest g s head.kind
                if total <= i
                then
                  let b1 ← prepare.rules.wanted plan2 gate1 from1 head
                  if b1
                  then ok prepare.rules.Route.Take
                  else ok prepare.rules.Route.Drop
                else ok prepare.rules.Route.Drop
          else
            match plan1 with
            | none => ok prepare.rules.Route.Drop
            | some plan2 =>
              let g ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.group
              let s ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.shape
              let i ← prepare.wire.longest g s head.kind
              if total <= i
              then
                let b1 ← prepare.rules.wanted plan2 gate1 from1 head
                if b1
                then ok prepare.rules.Route.Take
                else ok prepare.rules.Route.Drop
              else ok prepare.rules.Route.Drop
        else
          match plan1 with
          | none => ok prepare.rules.Route.Drop
          | some plan2 =>
            let g ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.group
            let s ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.shape
            let i ← prepare.wire.longest g s head.kind
            if total <= i
            then
              let b ← prepare.rules.wanted plan2 gate1 from1 head
              if b
              then ok prepare.rules.Route.Take
              else ok prepare.rules.Route.Drop
            else ok prepare.rules.Route.Drop
    else
      let plan1 ← prepare.rules.planned plan head
      let gate1 ← prepare.rules.running gate head
      if head.kind = prepare.wire.INVITE
      then
        let b := core.option.Option.is_none gate1
        if b
        then
          if total = 0#usize
          then
            let attempt ← lift (core.convert.num.FromUsizeU8.from head.attempt)
            let i ← prepare.rules.coordinator head.epoch attempt peers
            let carded1 ← if from1 = i
                          then ok carded
                          else ok true
            prepare.rules.invited plan1 attempt carded1 now patience
          else
            match plan1 with
            | none => ok prepare.rules.Route.Drop
            | some plan2 =>
              let g ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.group
              let s ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.shape
              let i ← prepare.wire.longest g s head.kind
              if total <= i
              then
                let b1 ← prepare.rules.wanted plan2 gate1 from1 head
                if b1
                then ok prepare.rules.Route.Take
                else ok prepare.rules.Route.Drop
              else ok prepare.rules.Route.Drop
        else
          match plan1 with
          | none => ok prepare.rules.Route.Drop
          | some plan2 =>
            let g ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.group
            let s ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.shape
            let i ← prepare.wire.longest g s head.kind
            if total <= i
            then
              let b1 ← prepare.rules.wanted plan2 gate1 from1 head
              if b1
              then ok prepare.rules.Route.Take
              else ok prepare.rules.Route.Drop
            else ok prepare.rules.Route.Drop
      else
        match plan1 with
        | none => ok prepare.rules.Route.Drop
        | some plan2 =>
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.group
          let s ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plan2.shape
          let i ← prepare.wire.longest g s head.kind
          if total <= i
          then
            let b ← prepare.rules.wanted plan2 gate1 from1 head
            if b
            then ok prepare.rules.Route.Take
            else ok prepare.rules.Route.Drop
          else ok prepare.rules.Route.Drop

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Calls}::take]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Calls.take
  {K : Type} (extKeysInst : ext.Keys K) (self : prepare.rules.Calls) 
  (keys : K) («from» : Std.Usize) (data : Slice Std.U8) :
  Result ((Option Bool) × prepare.rules.Calls)
  := do
  let b ←
    alloc.collections.btree.map.BTreeMap.contains_key
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.Usize)
      core.cmp.OrdUsize core.cmp.OrdUsize self.calls «from»
  if b
  then ok (none, self)
  else
    let v ← freshet.members.retirement self.tab
    let s := alloc.vec.Vec.deref v
    let b1 ← extKeysInst.verify keys «from» s data
    if b1
    then
      let o ← judge.signature data
      match o with
      | none => ok (some false, self)
      | some call =>
        let (_, bm) ←
          alloc.collections.btree.map.BTreeMap.insert
            core.core.clone.CloneGlobal core.cmp.OrdUsize self.calls «from»
            call
        ok (some true, { self with calls := bm })
    else ok (some false, self)

/-- [chain_locked::prepare::rules::file]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.file
  (table : Slice Std.U8) (holding : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← 4#usize + prepare.wire.DIGEST
  let i1 := Slice.len table
  let i2 ← i + i1
  let i3 := Slice.len holding
  let i4 ← i2 + i3
  let v := alloc.vec.Vec.with_capacity Std.U8 i4
  let bytes1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
  let i5 := Slice.len table
  let i6 ← lift (UScalar.cast .U32 i5)
  let a ← lift (core.num.U32.to_be_bytes i6)
  let s ← lift (Array.to_slice a)
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let bytes2 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes2
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 table
  let bytes3 := deref_mut_back1 v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes3
  let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 holding
  let bytes4 := deref_mut_back2 v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes4
  let s1 := alloc.vec.Vec.deref v7
  let digest ← prepare.wire.digest prepare.wire.FILE s1
  let (v8, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes4
  let s2 ← lift (Array.to_slice digest)
  let v9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s2
  ok (deref_mut_back3 v9)

/-- [chain_locked::prepare::rules::epoch_of]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.epoch_of
  («name» : Slice Std.U8) : Result (Option Std.U64) := do
  let i := Slice.len «name»
  if i < 8#usize
  then ok none
  else let i1 ← freshet.table.number «name» 0#usize 8#usize
       ok (some i1)

/-- [chain_locked::prepare::rules::read]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.read
  (n : Std.Usize) («name» : Slice Std.U8) (bytes1 : Slice Std.U8) :
  Result (Option (Std.U64 × freshet.table.Table × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))))
  := do
  let i := Slice.len bytes1
  let i1 ← 4#usize + prepare.wire.DIGEST
  if i < i1
  then ok none
  else
    let i2 := Slice.len bytes1
    let «end» ← i2 - prepare.wire.DIGEST
    let i3 ← freshet.table.number bytes1 0#usize 4#usize
    let i4 ← lift (UScalar.cast .Usize i3)
    let «at» ← 4#usize + i4
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes1 
        { «end» }
    let a ← prepare.wire.digest prepare.wire.FILE s
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
        { start := «end» }
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s1 s2
    if b
    then ok none
    else
      if «at» > «end»
      then ok none
      else
        let r ← freshet.setting.Setting.new n
        let o ← core.result.Result.ok r
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
              { start := 4#usize, «end» := «at» }
          let r1 ← freshet.table.Table.decode val s3
          let o1 ← core.result.Result.ok r1
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let o2 ← prepare.rules.epoch_of «name»
            let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s4 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
                  { start := «at», «end» }
              let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
              let z ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
              ok (some (val2, val1, z))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                (Std.U64 × freshet.table.Table × (zeroize.Zeroizing
                (alloc.vec.Vec Std.U8))) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (Std.U64 × freshet.table.Table × (zeroize.Zeroizing
              (alloc.vec.Vec Std.U8))) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (Std.U64 × freshet.table.Table × (zeroize.Zeroizing (alloc.vec.Vec
            Std.U8))) residual

/-- [chain_locked::prepare::rules::spare]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.spare
  (table : freshet.table.Table) (card : Option bytes.bytes.Bytes) :
  Result Bool
  := do
  match card with
  | none => ok true
  | some card1 =>
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref card1
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := 64#usize }
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) table.tab ()
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s1 s2

/-- [chain_locked::prepare::rules::surplus]: loop body 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.rules.surplus_loop.body
  (kept : Slice ((alloc.sync.Arc freshet.table.Table) × (zeroize.Zeroizing
  (alloc.vec.Vec Std.U8)))) (card : Option bytes.bytes.Bytes)
  («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len kept
  if «at» < i
  then
    let (a, _) ← Slice.index_usize kept «at»
    let t ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let b ← prepare.rules.spare t card
    if b
    then ok (done «at»)
    else let at1 ← «at» + 1#usize
         ok (cont at1)
  else ok (done «at»)

/-- [chain_locked::prepare::rules::surplus]: loop 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.rules.surplus_loop
  (kept : Slice ((alloc.sync.Arc freshet.table.Table) × (zeroize.Zeroizing
  (alloc.vec.Vec Std.U8)))) (card : Option bytes.bytes.Bytes)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => prepare.rules.surplus_loop.body kept card at1)
    «at»

/-- [chain_locked::prepare::rules::surplus]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.surplus
  (kept : Slice ((alloc.sync.Arc freshet.table.Table) × (zeroize.Zeroizing
  (alloc.vec.Vec Std.U8)))) (card : Option bytes.bytes.Bytes) :
  Result (Option Std.Usize)
  := do
  let «at» ← prepare.rules.surplus_loop kept card 0#usize
  let i := Slice.len kept
  if «at» < i
  then
    let i1 := Slice.len kept
    if i1 > prepare.rules.KEPT
    then ok (some «at»)
    else ok none
  else ok none

/-- [chain_locked::prepare::rules::within]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.within
  (epoch : Std.U64) (least : Std.U64) («end» : Option Std.U64) :
  Result Bool
  := do
  match «end» with
  | none => ok (least <= epoch)
  | some end1 => if least <= epoch
                 then ok (epoch < end1)
                 else ok false

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Erasure}::begin]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Erasure.begin
  (epoch : Std.U64) (runs : Option (Std.U64 × (Array Std.U8 64#usize))) :
  Result prepare.rules.Erasure
  := do
  match runs with
  | none =>
    ok (prepare.rules.Erasure.Span 0#u64 (some epoch) (alloc.vec.Vec.new
      Std.U8))
  | some p =>
    let (running, tab) := p
    let spared ← prepare.rules.name running tab
    ok (prepare.rules.Erasure.Span 0#u64 (some epoch) spared)

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Erasure}::recorded]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Erasure.recorded
  (epoch : Std.U64) (tab : Array Std.U8 64#usize) :
  Result prepare.rules.Erasure
  := do
  let o ← lift (U64.checked_add epoch 1#u64)
  let v ← prepare.rules.name epoch tab
  ok (prepare.rules.Erasure.Span epoch o v)

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Erasure}::running]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Erasure.running
  (epoch : Std.U64) (tab : Array Std.U8 64#usize) :
  Result prepare.rules.Erasure
  := do
  let o ← lift (U64.checked_add epoch 1#u64)
  let v ← prepare.rules.name epoch tab
  ok (prepare.rules.Erasure.Span 0#u64 o v)

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Erasure}::all]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Erasure.all : Result prepare.rules.Erasure := do
  ok (prepare.rules.Erasure.Span 0#u64 none (alloc.vec.Vec.new Std.U8))

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Erasure}::below]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Erasure.below
  (epoch : Std.U64) : Result prepare.rules.Erasure := do
  ok (prepare.rules.Erasure.Span 0#u64 (some epoch) (alloc.vec.Vec.new Std.U8))

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Erasure}::above]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Erasure.above
  (epoch : Std.U64) : Result prepare.rules.Erasure := do
  let o ← lift (U64.checked_add epoch 1#u64)
  match o with
  | none => ok (prepare.rules.Erasure.One (alloc.vec.Vec.new Std.U8))
  | some least =>
    ok (prepare.rules.Erasure.Span least none (alloc.vec.Vec.new Std.U8))

/-- [chain_locked::prepare::rules::{chain_locked::prepare::rules::Erasure}::takes]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.Erasure.takes
  (self : prepare.rules.Erasure) («name» : Slice Std.U8) : Result Bool := do
  let o ← prepare.rules.epoch_of «name»
  match o with
  | none => ok true
  | some epoch =>
    match self with
    | prepare.rules.Erasure.Span least «end» spared =>
      let b ← prepare.rules.within epoch least «end»
      if b
      then
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U8) spared ()
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) «name» s
      else ok false
    | prepare.rules.Erasure.One named =>
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          named ()
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 «name» s

/-- [chain_locked::prepare::rules::fair]: loop body 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.rules.fair_loop.body
  (named : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (rising : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rising)
  | some k =>
    if rising
    then
      let i ← k - 1#usize
      let i1 ← Slice.index_usize named i
      let i2 ← Slice.index_usize named k
      ok (cont (iter1, i1 < i2))
    else ok (cont (iter1, false))

/-- [chain_locked::prepare::rules::fair]: loop 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.rules.fair_loop
  (iter : core.ops.range.Range Std.Usize) (named : Slice Std.U8)
  (rising : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, rising1) => prepare.rules.fair_loop.body named iter1 rising1)
    (iter, rising)

/-- [chain_locked::prepare::rules::fair]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.fair
  (named : Slice Std.U8) (f : Std.Usize) : Result Bool := do
  let i := Slice.len named
  let i1 := Slice.len named
  prepare.rules.fair_loop { start := 1#usize, «end» := i1 } named (i <= f)

/-- [chain_locked::prepare::rules::holds]: loop body 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.rules.holds_loop.body
  (lack : Slice Std.U8) (dealer : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    if found
    then ok (cont (iter1, true))
    else
      let i ← Slice.index_usize lack k
      let i1 ← lift (core.convert.num.FromUsizeU8.from i)
      ok (cont (iter1, i1 = dealer))

/-- [chain_locked::prepare::rules::holds]: loop 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.rules.holds_loop
  (iter : core.ops.range.Range Std.Usize) (lack : Slice Std.U8)
  (dealer : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => prepare.rules.holds_loop.body lack dealer iter1
      found1)
    (iter, found)

/-- [chain_locked::prepare::rules::holds]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.holds
  (lack : Slice Std.U8) (dealer : Std.Usize) : Result Bool := do
  let i := Slice.len lack
  prepare.rules.holds_loop { start := 0#usize, «end» := i } lack dealer false

/-- [chain_locked::prepare::rules::short]: loop body 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.rules.short_loop.body
  (checking : freshet.prepare.coordinator.Checking) (f : Std.Usize)
  (lacks : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Slice.index_usize lacks l
    let i := alloc.vec.Vec.len v
    if i <= f
    then
      let i1 ← l + 1#usize
      let b ← freshet.prepare.coordinator.Checking.joined checking i1
      let out1 ← alloc.vec.Vec.push out b
      ok (cont (iter1, out1))
    else let out1 ← alloc.vec.Vec.push out false
         ok (cont (iter1, out1))

/-- [chain_locked::prepare::rules::short]: loop 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.rules.short_loop
  (iter : core.ops.range.Range Std.Usize)
  (checking : freshet.prepare.coordinator.Checking) (f : Std.Usize)
  (lacks : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, out1) => prepare.rules.short_loop.body checking f lacks iter1
      out1)
    (iter, out)

/-- [chain_locked::prepare::rules::short]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.short
  (checking : freshet.prepare.coordinator.Checking) (f : Std.Usize)
  (lacks : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Bool)
  := do
  let i := Slice.len lacks
  prepare.rules.short_loop { start := 0#usize, «end» := i } checking f lacks
    (alloc.vec.Vec.new Bool)

/-- [chain_locked::prepare::rules::missed]: loop body 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.rules.missed_loop.body
  (short : Slice Bool) (lacks : Slice (alloc.vec.Vec Std.U8))
  (dealer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let b ← Slice.index_usize short l
    if b
    then
      if l != dealer
      then
        let v ← Slice.index_usize lacks l
        let s := alloc.vec.Vec.deref v
        let b1 ← prepare.rules.holds s dealer
        if b1
        then
          let i ← lift (UScalar.cast .U8 l)
          let out1 ← alloc.vec.Vec.push out i
          ok (cont (iter1, out1))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [chain_locked::prepare::rules::missed]: loop 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.rules.missed_loop
  (iter : core.ops.range.Range Std.Usize) (short : Slice Bool)
  (lacks : Slice (alloc.vec.Vec Std.U8)) (dealer : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.rules.missed_loop.body short lacks dealer
      iter1 out1)
    (iter, out)

/-- [chain_locked::prepare::rules::missed]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.missed
  (short : Slice Bool) (lacks : Slice (alloc.vec.Vec Std.U8))
  (dealer : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len lacks
  prepare.rules.missed_loop { start := 0#usize, «end» := i } short lacks dealer
    (alloc.vec.Vec.new Std.U8)

/-- [chain_locked::prepare::rules::fetches]: loop body 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.rules.fetches_loop.body
  (i : Std.Usize) (lacks : Slice (alloc.vec.Vec Std.U8))
  (short : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (checking : freshet.prepare.coordinator.Checking)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    freshet.prepare.coordinator.Checking × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    freshet.prepare.coordinator.Checking))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, checking))
  | some i1 =>
    let s := alloc.vec.Vec.deref short
    let missed ← prepare.rules.missed s lacks i1
    let i2 := alloc.vec.Vec.len missed
    if i2 > i
    then
      let i3 ← i1 + 1#usize
      let checking1 ←
        freshet.prepare.coordinator.Checking.leave_out checking i3
      let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new Std.U8)
      ok (cont (iter1, checking1, out1))
    else
      let i3 ← i1 + 1#usize
      let s1 ← freshet.prepare.coordinator.Checking.front checking i3
      let b ← core.slice.Slice.is_empty s1
      if b
      then
        let i4 ← i1 + 1#usize
        let checking1 ←
          freshet.prepare.coordinator.Checking.leave_out checking i4
        let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new Std.U8)
        ok (cont (iter1, checking1, out1))
      else
        let out1 ← alloc.vec.Vec.push out missed
        ok (cont (iter1, checking, out1))

/-- [chain_locked::prepare::rules::fetches]: loop 0:
    Source: 'locked/src/prepare/rules.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.rules.fetches_loop
  (iter : core.ops.range.Range Std.Usize)
  (checking : freshet.prepare.coordinator.Checking) (i : Std.Usize)
  (lacks : Slice (alloc.vec.Vec Std.U8)) (short : alloc.vec.Vec Bool)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    freshet.prepare.coordinator.Checking)
  := do
  loop
    (fun (iter1, checking1, out1) => prepare.rules.fetches_loop.body i lacks
      short iter1 checking1 out1)
    (iter, checking, out)

/-- [chain_locked::prepare::rules::fetches]:
    Source: 'locked/src/prepare/rules.rs' -/
def _root_.chain_locked.prepare.rules.fetches
  (checking : freshet.prepare.coordinator.Checking)
  (setting : freshet.setting.Setting) (lacks : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    freshet.prepare.coordinator.Checking)
  := do
  let short ← prepare.rules.short checking setting.f lacks
  prepare.rules.fetches_loop { start := 0#usize, «end» := setting.n } checking
    setting.f lacks short (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

end chain_locked
