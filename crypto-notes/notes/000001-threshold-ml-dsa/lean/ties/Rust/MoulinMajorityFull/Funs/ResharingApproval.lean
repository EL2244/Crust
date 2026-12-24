-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.CoreSrcArrayMod
import Rust.MoulinMajorityFull.Funs.CoreSrcBorrow
import Rust.MoulinMajorityFull.Funs.CoreSrcTuple
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.ResharingApproval
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::resharing::approval::{impl core::default::Default for moulin_majority_full::resharing::approval::Approvals}::default]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.Approvals.Insts.CoreDefaultDefault.default
  : Result resharing.approval.Approvals := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
      ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)) (key_share.Committee
      × Std.U64)
  let bm1 ←
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
      ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))
      (resharing.approval.Joining × Std.U64)
  ok { old := bm, new := bm1 }

/-- [moulin_majority_full::resharing::approval::runs_of]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.runs_of
  {T : Type}
  (approved : alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) ×
  (Array Std.U8 64#usize)) (T × Std.U64) Global)
  (pair : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))) :
  Result Std.U64
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket ((Array Std.U8 64#usize) × (Array Std.U8
      64#usize))) (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize
      core.cmp.OrdU8) (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8))
      (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
      (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)) approved pair
  match o with
  | none => ok 0#u64
  | some earlier => let (_, i) := earlier
                    ok i

/-- [moulin_majority_full::resharing::approval::add]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.add
  {T : Type}
  (approved : alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) ×
  (Array Std.U8 64#usize)) (T × Std.U64) Global)
  (pair : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))) (values : T)
  (runs : Std.U64) :
  Result (alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) ×
    (Array Std.U8 64#usize)) (T × Std.U64) Global)
  := do
  let left ← resharing.approval.runs_of approved pair
  let i ← lift (core.num.U64.saturating_add left runs)
  let (_, approved1) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
      (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)) approved pair (values,
      i)
  ok approved1

/-- [moulin_majority_full::resharing::approval::{moulin_majority_full::resharing::approval::Approvals}::reshare]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.Approvals.reshare
  (self : resharing.approval.Approvals) (key_share1 : Array Std.U8 64#usize)
  (new : Slice Std.U8) (runs : Std.U64) :
  Result (Bool × resharing.approval.Approvals)
  := do
  let o ← key_share.Committee.read new
  match o with
  | none => ok (false, self)
  | some new1 =>
    if runs = 0#u64
    then ok (false, self)
    else
      let a ← key_share.Committee.hash new1
      let bm ← resharing.approval.add self.old (key_share1, a) new1 runs
      ok (true, { self with old := bm })

/-- [moulin_majority_full::resharing::approval::same_file]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.same_file
  (first : resharing.approval.Joining) (old : key_share.Committee)
  (key1 : fips.PublicKey) :
  Result Bool
  := do
  let a ← key_share.Committee.hash first.old
  let a1 ← key_share.Committee.hash old
  let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
  if b
  then
    let pk ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global first.key
    let a2 ← key_share.key_hash pk
    let a3 ← key_share.key_hash key1
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a2 a3
  else ok false

/-- [moulin_majority_full::resharing::approval::{moulin_majority_full::resharing::approval::Approvals}::join]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.Approvals.join
  (self : resharing.approval.Approvals) (report : Slice Std.U8)
  (old : Slice Std.U8) (new : Slice Std.U8) (runs : Std.U64) :
  Result (Bool × resharing.approval.Approvals)
  := do
  let o ← key_share.Committee.read old
  match o with
  | none => ok (false, self)
  | some old1 =>
    let o1 ← key_share.Committee.read new
    match o1 with
    | none => ok (false, self)
    | some new1 =>
      if runs > 0#u64
      then
        let a ← key_share.Committee.title old1
        let a1 ← key_share.Committee.title new1
        let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
        if b
        then
          let o2 ← key_share.Report.on old1 report
          match o2 with
          | none => ok (false, self)
          | some r =>
            let a2 ← key_share.Committee.hash new1
            let o3 ←
              alloc.collections.btree.map.BTreeMap.get
                core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket ((Array
                Std.U8 64#usize) × (Array Std.U8 64#usize)))
                (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize
                core.cmp.OrdU8) (Array.Insts.CoreCmpOrd 64#usize
                core.cmp.OrdU8)) (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd
                64#usize core.cmp.OrdU8) (Array.Insts.CoreCmpOrd 64#usize
                core.cmp.OrdU8)) self.new (r.name, a2)
            match o3 with
            | none =>
              let a3 ← alloc.sync.Arc.new r.key
              let bm ←
                resharing.approval.add self.new (r.name, a2)
                  ({ old := old1, new := new1, key := a3 } :
                  resharing.approval.Joining) runs
              ok (true, { self with new := bm })
            | some first =>
              let (j, i) := first
              if i = 0#u64
              then
                let a3 ← alloc.sync.Arc.new r.key
                let bm ←
                  resharing.approval.add self.new (r.name, a2)
                    ({ old := old1, new := new1, key := a3 } :
                    resharing.approval.Joining) runs
                ok (true, { self with new := bm })
              else
                let b1 ← resharing.approval.same_file j old1 r.key
                if b1
                then
                  let a3 ← alloc.sync.Arc.new r.key
                  let bm ←
                    resharing.approval.add self.new (r.name, a2)
                      ({ old := old1, new := new1, key := a3 } :
                      resharing.approval.Joining) runs
                  ok (true, { self with new := bm })
                else ok (false, self)
        else ok (false, self)
      else ok (false, self)

/-- [moulin_majority_full::resharing::approval::{moulin_majority_full::resharing::approval::Approvals}::left]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.Approvals.left
  (self : resharing.approval.Approvals) (key_share1 : Array Std.U8 64#usize)
  (new : Array Std.U8 64#usize) :
  Result (Array Std.U64 2#usize)
  := do
  let i ← resharing.approval.runs_of self.old (key_share1, new)
  let i1 ← resharing.approval.runs_of self.new (key_share1, new)
  ok (Array.make 2#usize [ i, i1 ])

/-- [moulin_majority_full::resharing::approval::in_order]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.in_order
  (task1 : task.Task) (old : key_share.Committee) (new : key_share.Committee)
  (key1 : fips.PublicKey) :
  Result Bool
  := do
  let b ← key_share.Committee.precedes old new
  if b
  then
    if task1.attempts = 0#u8
    then let a ← key_share.key_hash key1
         task.Task.names task1 a
    else ok false
  else ok false

/-- [moulin_majority_full::resharing::approval::pair]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.pair
  (task1 : task.Task) :
  Result (Option ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)))
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch task1.key_share
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch task1.new
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 => ok (some (val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)) residual

/-- [moulin_majority_full::resharing::approval::{moulin_majority_full::resharing::approval::Approvals}::runs]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.Approvals.runs
  (self : resharing.approval.Approvals) (task1 : task.Task) (new : Bool) :
  Result Std.U64
  := do
  let o ← resharing.approval.pair task1
  match o with
  | none => ok 0#u64
  | some pair =>
    if new
    then resharing.approval.runs_of self.new pair
    else resharing.approval.runs_of self.old pair

/-- [moulin_majority_full::resharing::approval::{impl core::clone::Clone for moulin_majority_full::resharing::approval::Joining}::clone]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.Joining.Insts.CoreCloneClone.clone
  (self : resharing.approval.Joining) : Result resharing.approval.Joining := do
  let c ← key_share.Committee.Insts.CoreCloneClone.clone self.old
  let c1 ← key_share.Committee.Insts.CoreCloneClone.clone self.new
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.key
  ok { old := c, new := c1, key := a }

/-- [moulin_majority_full::resharing::approval::{moulin_majority_full::resharing::approval::Approvals}::joined]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.Approvals.joined
  (self : resharing.approval.Approvals) (task1 : task.Task) :
  Result (Option resharing.approval.Joining)
  := do
  let o ← resharing.approval.pair task1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ←
      alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket ((Array Std.U8 64#usize) × (Array Std.U8
        64#usize))) (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize
        core.cmp.OrdU8) (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8))
        (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
        (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)) self.new val
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (j, _) := val1
      let j1 ← resharing.approval.Joining.Insts.CoreCloneClone.clone j
      ok (some j1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        resharing.approval.Joining residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      resharing.approval.Joining residual

/-- [moulin_majority_full::resharing::approval::{moulin_majority_full::resharing::approval::Approvals}::reshared_to]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.Approvals.reshared_to
  (self : resharing.approval.Approvals) (task1 : task.Task) :
  Result (Option key_share.Committee)
  := do
  let o ← resharing.approval.pair task1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ←
      alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket ((Array Std.U8 64#usize) × (Array Std.U8
        64#usize))) (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize
        core.cmp.OrdU8) (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8))
        (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
        (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)) self.old val
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (c, _) := val1
      let c1 ← key_share.Committee.Insts.CoreCloneClone.clone c
      ok (some c1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        key_share.Committee residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      key_share.Committee residual

/-- [moulin_majority_full::resharing::approval::spend]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.spend
  {T : Type}
  (approved : alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) ×
  (Array Std.U8 64#usize)) (T × Std.U64) Global)
  (pair : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))) :
  Result (alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) ×
    (Array Std.U8 64#usize)) (T × Std.U64) Global)
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket ((Array Std.U8 64#usize) × (Array Std.U8
      64#usize))) (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize
      core.cmp.OrdU8) (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8))
      (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
      (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)) approved pair
  match o with
  | none => ok (get_mut_back none)
  | some earlier =>
    let (t, i) := earlier
    let i1 ← lift (core.num.U64.saturating_sub i 1#u64)
    ok (get_mut_back (some (t, i1)))

/-- [moulin_majority_full::resharing::approval::{moulin_majority_full::resharing::approval::Approvals}::spend]:
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
def _root_.moulin_majority_full.resharing.approval.Approvals.spend
  (self : resharing.approval.Approvals) (task1 : task.Task) (new : Bool) :
  Result resharing.approval.Approvals
  := do
  let o ← resharing.approval.pair task1
  match o with
  | none => ok self
  | some pair =>
    if new
    then
      let bm ← resharing.approval.spend self.new pair
      ok { self with new := bm }
    else
      let bm ← resharing.approval.spend self.old pair
      ok { self with old := bm }

/-- Trait implementation: [moulin_majority_full::resharing::approval::{impl core::clone::Clone for moulin_majority_full::resharing::approval::Joining}]
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
@[reducible]
def _root_.moulin_majority_full.resharing.approval.Joining.Insts.CoreCloneClone : core.clone.Clone
  resharing.approval.Joining := {
  clone := resharing.approval.Joining.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::resharing::approval::{impl core::default::Default for moulin_majority_full::resharing::approval::Approvals}]
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
@[reducible]
def _root_.moulin_majority_full.resharing.approval.Approvals.Insts.CoreDefaultDefault :
  core.default.Default resharing.approval.Approvals := {
  default := resharing.approval.Approvals.Insts.CoreDefaultDefault.default
}

end moulin_majority_full
