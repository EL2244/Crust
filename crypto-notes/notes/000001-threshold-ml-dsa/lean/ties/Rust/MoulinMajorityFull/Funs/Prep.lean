-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Dealt
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Dealt
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.Prep
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::prep::{impl moulin_majority_full::prep::Running for moulin_majority_full::link::Link}::carry]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullPrepRunning.carry
  (self : link.Link) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result link.received.Received End) × link.Link)
  := do
  link.Link.exchange self fields data

/-- [moulin_majority_full::prep::{impl moulin_majority_full::prep::Running for moulin_majority_full::link::Link}::revealed]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullPrepRunning.revealed
  (self : link.Link) (program1 : program.Program) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let b ← quorum.Quorum.is_dealer q self.place
  if b
  then let s ← program.Program.outbound program1
       engine.padded self s
  else ok (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority_full::prep::{impl moulin_majority_full::prep::Running for moulin_majority_full::link::Link}::shared_deals]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullPrepRunning.shared_deals
  (self : link.Link) :
  Result (Option (alloc.sync.Arc packed.deal.PackedDeals))
  := do
  link.Link.impl.deals self

/-- [moulin_majority_full::prep::{impl moulin_majority_full::prep::Running for moulin_majority_full::link::Link}::link]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullPrepRunning.link
  (self : link.Link) : Result (Option link.Link) := do
  ok (some self)

/-- [moulin_majority_full::prep::{impl moulin_majority_full::prep::Running for moulin_majority_full::link::Link}::noted]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullPrepRunning.noted
  (self : link.Link) (check1 : Std.U32) (outcome : core.result.Result Unit End)
  :
  Result ((core.result.Result Unit End) × link.Link)
  := do
  link.Link.note self check1 outcome

/-- [moulin_majority_full::prep::{impl moulin_majority_full::prep::Running for moulin_majority_full::link::Link}::quorum]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullPrepRunning.quorum
  (self : link.Link) : Result (alloc.sync.Arc quorum.Quorum) := do
  ok self.quorum

/-- [moulin_majority_full::prep::{impl moulin_majority_full::prep::Running for moulin_majority_full::link::Link}::rid]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullPrepRunning.rid
  (self : link.Link) : Result (Array Std.U8 64#usize) := do
  ok self.rid

/-- Trait implementation: [moulin_majority_full::prep::{impl moulin_majority_full::prep::Running for moulin_majority_full::link::Link}]
    Source: 'moulin/majority-full/src/prep.rs' -/
@[reducible]
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullPrepRunning : prep.Running link.Link
  := {
  rid := link.Link.Insts.Moulin_majority_fullPrepRunning.rid
  quorum := link.Link.Insts.Moulin_majority_fullPrepRunning.quorum
  noted := link.Link.Insts.Moulin_majority_fullPrepRunning.noted
  link := link.Link.Insts.Moulin_majority_fullPrepRunning.link
  shared_deals := link.Link.Insts.Moulin_majority_fullPrepRunning.shared_deals
  revealed := link.Link.Insts.Moulin_majority_fullPrepRunning.revealed
  carry := link.Link.Insts.Moulin_majority_fullPrepRunning.carry
}

/-- [moulin_majority_full::prep::Running::revealed]:
    Source: 'moulin/majority-full/src/prep.rs' -/
@[trait_default]
def _root_.moulin_majority_full.prep.Running.revealed.default
  {Self : Type} (self : Self) (_program : program.Program) :
  Result (alloc.vec.Vec Std.U8)
  := do
  ok (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority_full::prep::Running::shared_deals]:
    Source: 'moulin/majority-full/src/prep.rs' -/
@[trait_default]
def _root_.moulin_majority_full.prep.Running.shared_deals.default
  {Self : Type} (self : Self) :
  Result (Option (alloc.sync.Arc packed.deal.PackedDeals))
  := do
  ok none

/-- [moulin_majority_full::prep::Running::link]:
    Source: 'moulin/majority-full/src/prep.rs' -/
@[trait_default]
def _root_.moulin_majority_full.prep.Running.link.default
  {Self : Type} (self : Self) : Result (Option link.Link) := do
  ok none

/-- [moulin_majority_full::prep::Running::noted]:
    Source: 'moulin/majority-full/src/prep.rs' -/
@[trait_default]
def _root_.moulin_majority_full.prep.Running.noted.default
  {Self : Type} (self : Self) (_check : Std.U32)
  (outcome : core.result.Result Unit End) :
  Result ((core.result.Result Unit End) × Self)
  := do
  ok (outcome, self)

/-- [moulin_majority_full::prep::append]: loop body 0:
    Source: 'moulin/majority-full/src/prep.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.prep.append_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) data i
    let (v1, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
    let all1 ← alloc.vec.Vec.push all v1
    let data1 := index_mut_back v2
    ok (cont (iter1, all1, data1))

/-- [moulin_majority_full::prep::append]: loop 0:
    Source: 'moulin/majority-full/src/prep.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.prep.append_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1, data1) => prep.append_loop.body iter1 all1 data1)
    (iter, all, data)

/-- [moulin_majority_full::prep::append]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.prep.append
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len data
  prep.append_loop { start := 0#usize, «end» := i } all data

/-- [moulin_majority_full::prep::reveal_beside]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.prep.reveal_beside
  {T0 : Type} (RunningInst : prep.Running T0) (role : T0)
  (program1 : program.Program) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result link.received.Received End) × T0 ×
    program.Program)
  := do
  let i ← program.Program.waiting program1
  let f ← wire.Field.revealed i
  let all_fields ← alloc.vec.Vec.push (alloc.vec.Vec.new wire.Field) f
  let s := alloc.vec.Vec.deref fields
  let all_fields1 ←
    alloc.vec.Vec.extend_from_slice wire.Field.Insts.CoreCloneClone all_fields
      s
  let v ← RunningInst.revealed role program1
  let all_data ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v
  let all_data1 ← prep.append all_data data
  let (r, role1) ← RunningInst.carry role all_fields1 all_data1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v1 ←
      link.received.Received.values
        field.Fp.Insts.Moulin_majority_fullFieldScalar val 0#usize
    let s1 := alloc.vec.Vec.deref v1
    let program2 ← program.Program.receive program1 s1
    ok (core.result.Result.Ok val, role1, program2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.received.Received (core.convert.FromSame End) residual
    ok (r1, role1, program1)

/-- [moulin_majority_full::prep::reveal]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.prep.reveal
  {T0 : Type} (RunningInst : prep.Running T0) (role : T0)
  (program1 : program.Program) :
  Result ((core.result.Result Unit End) × T0 × program.Program)
  := do
  let (r, role1, program2) ←
    prep.reveal_beside RunningInst role program1 (alloc.vec.Vec.new wire.Field)
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok (), role1, program2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, role1, program2)

/-- [moulin_majority_full::prep::taking]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.prep.taking
  {T0 : Type} (RunningInst : prep.Running T0) (role : T0) (deals : dealt.Deals)
  (own : Option (((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
  (alloc.vec.Vec field.Fq))) × ((secret.Secret (alloc.vec.Vec field.Fp)) ×
  (secret.Secret (alloc.vec.Vec field.Fq)))))
  (received : link.received.Received) (room : Std.Usize) :
  Result dealt.Points
  := do
  match own with
  | none => dealt.Points.Insts.CoreDefaultDefault.default
  | some own1 =>
    let o ← RunningInst.link role
    match o with
    | none => dealt.Points.Insts.CoreDefaultDefault.default
    | some link1 => dealt.Deals.take_at deals link1 own1 received room

/-- [moulin_majority_full::prep::dealing]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.prep.dealing
  {T0 : Type} (RunningInst : prep.Running T0) (role : T0) (deals : dealt.Deals)
  :
  Result ((Option (((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
    (alloc.vec.Vec field.Fq))) × ((secret.Secret (alloc.vec.Vec field.Fp)) ×
    (secret.Secret (alloc.vec.Vec field.Fq))))) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  let o ← RunningInst.link role
  match o with
  | none =>
    let y ←
      lift (Std.Array.to_slice
        (Array.make 2#usize [
           alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8
           ] : Array (alloc.vec.Vec Std.U8) 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (none, ret)
  | some link1 =>
    let (own, dealt1) ← dealt.Deals.send deals link1
    ok (some own, dealt1)

/-- [moulin_majority_full::prep::deal]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.prep.deal
  {T0 : Type} (RunningInst : prep.Running T0) (role : T0) (sizes : dealt.Sizes)
  (more : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (dealt.Points × program.Program ×
    link.received.Received) End) × T0)
  := do
  let deals ← dealt.Sizes.deals sizes
  let a ← RunningInst.quorum role
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let fields ← dealt.Deals.fields deals q
  let s := alloc.vec.Vec.deref more
  let fields1 ←
    alloc.vec.Vec.extend_from_slice wire.Field.Insts.CoreCloneClone fields s
  let (own, all) ← prep.dealing RunningInst role deals
  let all1 ← prep.append all data
  let (r, role1) ← RunningInst.carry role fields1 all1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← dealt.Sizes.room sizes
    let points ← prep.taking RunningInst role1 deals own val i
    let (program1, points1) ← dealt.Sizes.program sizes points
    ok (core.result.Result.Ok (points1, program1, val), role1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (dealt.Points × program.Program × link.received.Received)
        (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::prep::nonce]:
    Source: 'moulin/majority-full/src/prep.rs' -/
def _root_.moulin_majority_full.prep.nonce
  (fresh : hash.Stream) : Result ((alloc.vec.Vec Std.U8) × hash.Stream) := do
  let (a, fresh1) ← hash.Stream.bytes 64#usize fresh
  let s ← lift (Array.to_slice a)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  ok (v, fresh1)

end moulin_majority_full
