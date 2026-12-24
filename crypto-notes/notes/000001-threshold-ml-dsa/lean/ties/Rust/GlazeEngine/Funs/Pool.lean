-- Written by code/translate.sh from the crate glaze-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeEngine.Types
import Rust.GlazeEngine.Ext
import Rust.GlazeEngine.Funs.AllocSrcVecMod
import Rust.GlazeEngine.Funs.CoreSrcArrayEquality
import Rust.GlazeEngine.Funs.Gates
import Rust.GlazeEngine.Funs.Pads
import Rust.GlazeEngine.Funs.Place
import Rust.GlazeEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_engine

variable [X : Ext]

/-- [glaze_engine::pool::DESIGN]
    Source: 'glaze/engine/src/pool.rs' -/
@[global_simps, irreducible]
def _root_.glaze_engine.pool.DESIGN : Array Std.U8 8#usize :=
  Array.make 8#usize [
    103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 112#u8, 108#u8
    ]

/-- [glaze_engine::pool::LONGEST_CHAIN]
    Source: 'glaze/engine/src/pool.rs' -/
@[global_simps, irreducible]
def _root_.glaze_engine.pool.LONGEST_CHAIN : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 22#usize, 23#usize ]

/-- [glaze_engine::pool::{impl core::clone::Clone for glaze_engine::pool::Request}::clone]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.Insts.CoreCloneClone.clone
  (self : pool.Request) : Result pool.Request := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.set
  let i ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.chain)
  let i2 ← lift (core.clone.impls.CloneU64.clone self.far)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.group
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.signers)
  let i4 ← lift (core.clone.impls.CloneUsize.clone self.parties)
  let i5 ← lift (core.clone.impls.CloneU8.clone self.row)
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      65#usize core.clone.CloneU8) self.name
  ok
    {
      set := v,
      attempts := i,
      chain := i1,
      far := i2,
      group := a,
      signers := i3,
      parties := i4,
      row := i5,
      «name» := o
    }

/-- Trait implementation: [glaze_engine::pool::{impl core::clone::Clone for glaze_engine::pool::Request}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
def _root_.glaze_engine.pool.Request.Insts.CoreCloneClone : core.clone.Clone pool.Request := {
  clone := pool.Request.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_engine::pool::{impl core::marker::StructuralPartialEq for glaze_engine::pool::Request}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
def _root_.glaze_engine.pool.Request.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq pool.Request := {
}

/-- [glaze_engine::pool::{impl core::cmp::PartialEq<glaze_engine::pool::Request> for glaze_engine::pool::Request}::eq]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.Insts.CoreCmpPartialEqRequest.eq
  (self : pool.Request) (other : pool.Request) : Result Bool := do
  if self.far = other.far
  then
    if self.row = other.row
    then
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize 
          self.set other.set
      if b
      then
        if self.attempts = other.attempts
        then
          if self.chain = other.chain
          then
            let b1 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                self.group other.group
            if b1
            then
              if self.signers = other.signers
              then
                if self.parties = other.parties
                then
                  core.option.Option.Insts.CoreCmpPartialEqOption.eq
                    (Array.Insts.CoreCmpPartialEqArray 65#usize
                    core.cmp.PartialEqU8) self.name other.name
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [glaze_engine::pool::{impl core::cmp::PartialEq<glaze_engine::pool::Request> for glaze_engine::pool::Request}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
impl_def pool.Request.Insts.CoreCmpPartialEqRequest : core.cmp.PartialEq
  pool.Request pool.Request := {
  eq := pool.Request.Insts.CoreCmpPartialEqRequest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pool.Request.Insts.CoreCmpPartialEqRequest
}

/-- [glaze_engine::pool::{impl core::cmp::Eq for glaze_engine::pool::Request}::assert_fields_are_eq]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.Insts.CoreCmpEq.assert_fields_are_eq
  (self : pool.Request) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_engine::pool::{impl core::cmp::Eq for glaze_engine::pool::Request}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
def _root_.glaze_engine.pool.Request.Insts.CoreCmpEq : core.cmp.Eq pool.Request := {
  partialEqInst := pool.Request.Insts.CoreCmpPartialEqRequest
  assert_fields_are_eq := pool.Request.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::new]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.new
  (group : glaze.session.Group) (set : Slice Std.Usize) (blocks : Std.Usize) :
  Result pool.Request
  := do
  let i ← glaze.session.Group.impl.per_block group
  let o ← lift (Usize.checked_mul blocks i)
  let attempts ←
    match o with
    | none => ok core.num.Usize.MAX
    | some attempts1 => ok attempts1
  let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
  let r ← glaze.session.Group.impl.row group
  let d ← glaze.session.Group.impl.derived group
  let d1 ← glaze.session.Group.impl.derived group
  let i1 ← glaze.comb.far d.level d1.window
  let a ← glaze.session.group_digest group
  let r1 ← glaze.session.Group.impl.row group
  let r2 ← glaze.session.Group.impl.row group
  let r3 ← glaze.session.Group.impl.row group
  let o1 ← glaze.session.Group.impl.name group
  ok
    {
      set := v,
      attempts,
      chain := r.chain,
      far := i1,
      group := a,
      signers := r1.signers,
      parties := r2.n,
      row := r3.number,
      «name» := o1
    }

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::set]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.impl.set
  (self : pool.Request) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.set)

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::attempts]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.impl.attempts (self : pool.Request) : Result Std.Usize := do
  ok self.attempts

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::task]: loop body 0:
    Source: 'glaze/engine/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pool.Request.task_loop.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (signers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signers)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← i1 + 1#usize
    let i3 ← lift (UScalar.cast .U8 i2)
    let signers1 ← alloc.vec.Vec.push signers i3
    ok (cont (iter1, signers1))

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::task]: loop 0:
    Source: 'glaze/engine/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_engine.pool.Request.task_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (signers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, signers1) => pool.Request.task_loop.body v iter1 signers1)
    (iter, signers)

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::task]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.task (self : pool.Request) : Result moulin_mpc.task.Task := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 112#u8, 111#u8, 111#u8,
        108#u8, 45#u8, 116#u8, 97#u8, 115#u8, 107#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let i ← lift (UScalar.cast .U32 self.attempts)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let i1 ← lift (UScalar.cast .U16 self.chain)
  let a1 ← lift (core.num.U16.to_le_bytes i1)
  let s2 ← lift (Array.to_slice a1)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let a2 ← lift (core.num.U64.to_le_bytes self.far)
  let s3 ← lift (Array.to_slice a2)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  let x4 ←
    match self.name with
    | none => ok x3
    | some «name» =>
      do
      let s4 ← lift (Array.to_slice «name»)
      mldsa.keccak.Xof.absorb_string x3 s4
  let i2 := alloc.vec.Vec.len self.set
  let signers := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := alloc.vec.Vec.len self.set
  let signers1 ←
    pool.Request.task_loop { start := 0#usize, «end» := i3 } self.set signers
  let a3 ← mldsa.keccak.Xof.digest64 x4
  ok
    {
      design := pool.DESIGN,
      kind := moulin_mpc.task.Kind.Batch,
      attempts := 0#u8,
      committee := self.group,
      signers := signers1,
      «name» := (some a3),
      resharing := none
    }

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::seed]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.seed
  (self : pool.Request) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 101#u8, 110#u8, 103#u8,
        105#u8, 110#u8, 101#u8, 45#u8, 99#u8, 114#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice self.group)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  mldsa.keccak.Xof.digest64 x1

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::placement]: loop body 0:
    Source: 'glaze/engine/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pool.Request.placement_loop.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i1
    let b : Bool ←
      if i2 < 128#usize
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v i1
        ok (i3 < i)
      else ok false
    let b1 : Bool ←
      if i1 = 0#usize
      then ok true
      else
        do
        let i3 ← i1 - 1#usize
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v i3
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v i1
        ok (i4 < i5)
    ok (cont (iter1, (fits && b) && b1))

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::placement]: loop 0:
    Source: 'glaze/engine/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_engine.pool.Request.placement_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => pool.Request.placement_loop.body v i iter1 fits1)
    (iter, fits)

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::placement]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.placement
  (self : pool.Request) :
  Result (core.result.Result place.Placement moulin_mpc.error.Abort)
  := do
  let b := core.option.Option.is_some self.name
  let i ← lift (UScalar.cast_fromBool .Usize b)
  let longest ← Array.index_usize pool.LONGEST_CHAIN i
  let i1 := alloc.vec.Vec.len self.set
  let fits : Bool ←
    if i1 >= 2#usize
    then
      let i2 := alloc.vec.Vec.len self.set
      if i2 = self.signers
      then ok (self.chain <= longest)
      else ok false
    else ok false
  let i2 := alloc.vec.Vec.len self.set
  let fits1 ←
    pool.Request.placement_loop { start := 0#usize, «end» := i2 } self.set
      self.parties fits
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task fits1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← place.Placement.new self.attempts self.chain
    match o with
    | none => ok (core.result.Result.Err moulin_mpc.error.Abort.Task)
    | some place1 => ok (core.result.Result.Ok place1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      place.Placement (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [glaze_engine::pool::{glaze_engine::pool::Request}::expand]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Request.expand
  (self : pool.Request) (crs : moulin_mpc.crs.Crs) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    moulin_mpc.crs.Crs)
  := do
  let r ← pool.Request.placement self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← pool.Request.seed self
    let t ← pool.Request.task self
    let s := alloc.vec.Vec.deref t.signers
    let l ← place.Placement.impl.layout val
    let crs1 ← moulin_mpc.crs.Crs.expand_for crs (some a) s l
    ok (core.result.Result.Ok (), crs1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, crs)

/-- [glaze_engine::pool::pool_id]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.pool_id
  (digest : Array Std.U8 64#usize) : Result (Array Std.U8 32#usize) := do
  let s ← lift (Array.to_slice digest)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze/pool-id") s1
  let (a, _) ← glaze.draw.Draw.key d
  ok a

/-- [glaze_engine::pool::{impl core::clone::Clone for glaze_engine::pool::Phase}::clone]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Phase.Insts.CoreCloneClone.clone
  (self : pool.Phase) : Result pool.Phase := do
  ok self

/-- Trait implementation: [glaze_engine::pool::{impl core::clone::Clone for glaze_engine::pool::Phase}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
def _root_.glaze_engine.pool.Phase.Insts.CoreCloneClone : core.clone.Clone pool.Phase := {
  clone := pool.Phase.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_engine::pool::{impl core::marker::Copy for glaze_engine::pool::Phase}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
def _root_.glaze_engine.pool.Phase.Insts.CoreMarkerCopy : core.marker.Copy pool.Phase := {
  cloneInst := pool.Phase.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_engine::pool::{impl core::marker::StructuralPartialEq for glaze_engine::pool::Phase}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
def _root_.glaze_engine.pool.Phase.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq pool.Phase := {
}

/-- [glaze_engine::pool::{impl core::cmp::PartialEq<glaze_engine::pool::Phase> for glaze_engine::pool::Phase}::eq]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Phase.Insts.CoreCmpPartialEqPhase.eq
  (self : pool.Phase) (other : pool.Phase) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | pool.Phase.Engine __self_0 =>
      match other with
      | pool.Phase.Engine __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | pool.Phase.Program => ok true
      | pool.Phase.Check _ => ok true
    | pool.Phase.Program => ok true
    | pool.Phase.Check __self_0 =>
      match other with
      | pool.Phase.Engine _ => ok true
      | pool.Phase.Program => ok true
      | pool.Phase.Check __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [glaze_engine::pool::{impl core::cmp::PartialEq<glaze_engine::pool::Phase> for glaze_engine::pool::Phase}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
impl_def pool.Phase.Insts.CoreCmpPartialEqPhase : core.cmp.PartialEq pool.Phase
  pool.Phase := {
  eq := pool.Phase.Insts.CoreCmpPartialEqPhase.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pool.Phase.Insts.CoreCmpPartialEqPhase
}

/-- [glaze_engine::pool::{impl core::cmp::Eq for glaze_engine::pool::Phase}::assert_fields_are_eq]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Phase.Insts.CoreCmpEq.assert_fields_are_eq
  (self : pool.Phase) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_engine::pool::{impl core::cmp::Eq for glaze_engine::pool::Phase}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
def _root_.glaze_engine.pool.Phase.Insts.CoreCmpEq : core.cmp.Eq pool.Phase := {
  partialEqInst := pool.Phase.Insts.CoreCmpPartialEqPhase
  assert_fields_are_eq := pool.Phase.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_engine::pool::{glaze_engine::pool::Pool<E>}::new]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.new
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (channel : moulin_mpc.channel.Channel) (coins : moulin_mpc.coins.Coins)
  (place1 : place.Placement) (far : Std.U64) (own : Option pool.Own) :
  Result (pool.Pool E)
  := do
  let l ← place.Placement.impl.layout place1
  let prep ← moulin_mpc.prep.Prep.new moulin_mpcengineEngineInst l
  let gates1 ← gates.Gates.new place1 far
  ok
    {
      channel,
      coins,
      prep,
      gates := gates1,
      phase := (pool.Phase.Engine 0#usize),
      own,
      kept := (alloc.vec.Vec.new glaze.session.Coin)
    }

/-- [glaze_engine::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, glaze::session::Coins, [u8; 32usize]> for glaze_engine::pool::Pool<E>}::coordinator_result]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.coordinator_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) :
  Result ((core.result.Result (Array Std.U8 32#usize) moulin_mpc.error.Abort) ×
    (pool.Pool E))
  := do
  let a ← pool.pool_id self.channel.digest
  ok (core.result.Result.Ok a, self)

/-- [glaze_engine::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, glaze::session::Coins, [u8; 32usize]> for glaze_engine::pool::Pool<E>}::party_result]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.party_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) :
  Result ((core.result.Result glaze.session.Coins moulin_mpc.error.Abort) ×
    (pool.Pool E))
  := do
  let (coins, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault glaze.session.Coin)
      self.kept
  let pool1 ← pool.pool_id self.channel.digest
  match self.own with
  | none =>
    ok (core.result.Result.Err moulin_mpc.error.Abort.OutOfTurn,
      { self with kept := v })
  | some o =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut coins)
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) o.pairs
    let s1 := alloc.vec.Vec.deref v1
    let s2 := alloc.vec.Vec.deref o.request.set
    let s3 ← pads.pad s s1 self.channel.place s2 pool1 self.channel.sid
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        o.request.set self.channel.place
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneUsize o.request.set
    let coins1 := deref_mut_back s3
    let c ←
      glaze.session.Coins.new pool1 v2 party o.request.group o.request.chain
        o.request.far o.request.name coins1
    ok (core.result.Result.Ok c, { self with kept := v })

/-- [glaze_engine::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, glaze::session::Coins, [u8; 32usize]> for glaze_engine::pool::Pool<E>}::hand_out]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.hand_out
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← moulin_mpc.parties.Parties.count self.channel.parties
  moulin_mpc.prep.Prep.hand_out moulin_mpcengineEngineInst self.prep i sums

/-- [glaze_engine::pool::{glaze_engine::pool::Pool<E>}::program]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.program
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (pool.Pool E))
  := do
  let (r, g, p) ← gates.Gates.impl.stage self.gates self.prep.program
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then
      let r1 ←
        moulin_mpc.prep.Prep.opening moulin_mpcengineEngineInst
          { self.prep with program := p } self.channel
      ok (core.result.Result.Ok r1,
        {
          self
            with
            prep := { self.prep with program := p },
            gates := g,
            phase := pool.Phase.Program
        })
    else
      let (b, v) ←
        if self.channel.is_party
        then do
             let v1 ← gates.Gates.keep g p
             ok (true, v1)
        else ok (false, self.kept)
      let (r1, p1, c) ←
        moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst
          { self.prep with program := p } 0#usize crs
          { self.channel with is_party := b } self.coins landed
      ok (r1,
        {
          self
            with
            channel := { self.channel with is_party := b },
            coins := c,
            prep := p1,
            gates := g,
            phase := (pool.Phase.Check 0#usize),
            kept := v
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1,
      {
        self
          with
          prep := { self.prep with program := p },
          gates := g,
          phase := pool.Phase.Program
      })

/-- [glaze_engine::pool::{glaze_engine::pool::Pool<E>}::engine]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.engine
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (crs : moulin_mpc.crs.Crs) (number : Std.Usize)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (pool.Pool E))
  := do
  let (before, step) ←
    match number.val with
    | 0 =>
      do
      let f ← moulin_mpc.rounds.commitments 3#usize
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (ret, moulin_mpc.engine.Step.Upload)
    | 1 =>
      do
      let f ← moulin_mpc.rounds.toss 1#u8
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (ret, moulin_mpc.engine.Step.JointKey)
    | _ =>
      ok (alloc.vec.Vec.new moulin_mpc.wire.Field,
        moulin_mpc.engine.Step.Multiply)
  let self1 ←
    if number = 1#usize
    then
      do
      let t ← moulin_mpc.toss.Tosses.keep self.prep.tosses landed 0#usize
      ok { self with prep := { self.prep with tosses := t } }
    else ok self
  if self1.channel.is_party
  then
    match number.val with
    | 0 =>
      let c ← moulin_mpc.coins.Coins.derive self1.coins self1.channel.sid
      let (r, p) ←
        moulin_mpc.prep.Prep.upload moulin_mpcengineEngineInst self1.prep crs
          self1.channel c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst p
        let i ← moulin_mpc.parties.Parties.count self1.channel.parties
        let fields ←
          moulin_mpc.rounds.around moulin_mpcengineEngineInst before step l i
            (alloc.vec.Vec.new moulin_mpc.wire.Field)
        let i1 ← 0#usize + 1#usize
        let r1 ← moulin_mpc.channel.Round.with_first fields val
        ok (core.result.Result.Ok r1,
          { self1 with coins := c, prep := p, phase := (pool.Phase.Engine i1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r1, { self1 with coins := c, prep := p })
    | 1 =>
      let (r, p) ←
        moulin_mpc.prep.Prep.key moulin_mpcengineEngineInst self1.prep
          self1.channel self1.coins landed 1#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst p
        let i ← moulin_mpc.parties.Parties.count self1.channel.parties
        let fields ←
          moulin_mpc.rounds.around moulin_mpcengineEngineInst before step l i
            (alloc.vec.Vec.new moulin_mpc.wire.Field)
        let i1 ← 1#usize + 1#usize
        let r1 ← moulin_mpc.channel.Round.with_first fields val
        ok (core.result.Result.Ok r1,
          { self1 with prep := p, phase := (pool.Phase.Engine i1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r1, { self1 with prep := p })
    | _ =>
      let (r, p) ←
        moulin_mpc.prep.Prep.multiply moulin_mpcengineEngineInst self1.prep crs
          self1.channel self1.coins landed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst p
        let i ← moulin_mpc.parties.Parties.count self1.channel.parties
        let fields ←
          moulin_mpc.rounds.around moulin_mpcengineEngineInst before step l i
            (alloc.vec.Vec.new moulin_mpc.wire.Field)
        let i1 ← number + 1#usize
        let r1 ← moulin_mpc.channel.Round.with_first fields val
        ok (core.result.Result.Ok r1,
          { self1 with prep := p, phase := (pool.Phase.Engine i1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r1, { self1 with prep := p })
  else
    let l ←
      moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self1.prep
    let i ← moulin_mpc.parties.Parties.count self1.channel.parties
    let fields ←
      moulin_mpc.rounds.around moulin_mpcengineEngineInst before step l i
        (alloc.vec.Vec.new moulin_mpc.wire.Field)
    let i1 ← number + 1#usize
    let r ←
      moulin_mpc.channel.Round.with_first fields (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r,
      { self1 with phase := (pool.Phase.Engine i1) })

/-- [glaze_engine::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, glaze::session::Coins, [u8; 32usize]> for glaze_engine::pool::Pool<E>}::step]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (pool.Pool E))
  := do
  let s := alloc.vec.Vec.deref self.channel.parties.signers
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let held ← moulin_mpc.crs.Crs.holds crs self.channel.crs_seed s l
  let (b, held1) ←
    if self.channel.is_party
    then ok (true, held)
    else ok (false, true)
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task held1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self.phase with
    | pool.Phase.Engine number =>
      if number < 3#usize
      then
        let (r1, self1) ←
          pool.Pool.engine moulin_mpcengineEngineInst
            { self with channel := { self.channel with is_party := b } } crs
            number landed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r2, self1)
      else
        let (r1, p) ←
          moulin_mpc.prep.Prep.take_products moulin_mpcengineEngineInst
            self.prep { self.channel with is_party := b } landed 0#usize
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r2, self1) ←
            pool.Pool.program moulin_mpcengineEngineInst
              {
                self
                  with
                  channel := { self.channel with is_party := b }, prep := p
              } crs landed
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val),
              self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                moulin_mpc.session.Next (core.convert.FromSame
                moulin_mpc.error.Abort) residual
            ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r2,
            {
              self
                with
                channel := { self.channel with is_party := b }, prep := p
            })
    | pool.Phase.Program =>
      let v ←
        moulin_mpc.channel.Landed.values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
      let s1 := alloc.vec.Vec.deref v
      let p ← moulin_mpc.program.Program.receive self.prep.program s1
      let (r1, self1) ←
        pool.Pool.program moulin_mpcengineEngineInst
          {
            self
              with
              channel := { self.channel with is_party := b },
              prep := { self.prep with program := p }
          } crs landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | pool.Phase.Check number =>
      let i ← number + 1#usize
      if i = moulin_mpc.prep.CHECK_ROUNDS
      then
        ok (core.result.Result.Ok moulin_mpc.session.Next.Done,
          { self with channel := { self.channel with is_party := b } })
      else
        let i1 ← number + 1#usize
        let i2 ← number + 1#usize
        let (r1, p, c) ←
          moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst 
            self.prep i2 crs { self.channel with is_party := b } self.coins
            landed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val),
            {
              self
                with
                channel := { self.channel with is_party := b },
                coins := c,
                prep := p,
                phase := (pool.Phase.Check i1)
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r2,
            {
              self
                with
                channel := { self.channel with is_party := b },
                coins := c,
                prep := p,
                phase := (pool.Phase.Check i1)
            })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.session.Next (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with channel := { self.channel with is_party := b } })

/-- [glaze_engine::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, glaze::session::Coins, [u8; 32usize]> for glaze_engine::pool::Pool<E>}::channel]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.channel
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel → pool.Pool
    E))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- Trait implementation: [glaze_engine::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, glaze::session::Coins, [u8; 32usize]> for glaze_engine::pool::Pool<E>}]
    Source: 'glaze/engine/src/pool.rs' -/
@[reducible]
def _root_.glaze_engine.pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832 {E : Type}
  (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E) :
  moulin_mpc.session.Session (pool.Pool E) moulin_mpc.crs.Crs
  glaze.session.Coins (Array Std.U8 32#usize) := {
  channel := pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.channel
    moulin_mpcengineEngineInst
  served := moulin_mpc.session.Session.served.default glaze.session.Coins
    (Array Std.U8 32#usize)
  step := pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step
    moulin_mpcengineEngineInst
  hand_out :=
    pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.hand_out
    moulin_mpcengineEngineInst
  party_result :=
    pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.party_result
    moulin_mpcengineEngineInst
  coordinator_result :=
    pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.coordinator_result
    moulin_mpcengineEngineInst
}

/-- [glaze_engine::pool::{glaze_engine::pool::Pool<E>}::party]: loop body 0:
    Source: 'glaze/engine/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pool.Pool.party_loop.body
  (key : glaze.session.Key) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (glaze.session.Key × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (key, «at»))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    if i1 = key.id
    then ok (cont (iter1, i))
    else ok (cont (iter1, «at»))

/-- [glaze_engine::pool::{glaze_engine::pool::Pool<E>}::party]: loop 0:
    Source: 'glaze/engine/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_engine.pool.Pool.party_loop
  (iter : core.ops.range.Range Std.Usize) (key : glaze.session.Key)
  (v : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result (glaze.session.Key × Std.Usize)
  := do
  loop
    (fun (iter1, at1) => pool.Pool.party_loop.body key v iter1 at1)
    (iter, «at»)

/-- [glaze_engine::pool::{glaze_engine::pool::Pool<E>}::party]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.party
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (key : glaze.session.Key) (request : pool.Request)
  (task : Slice Std.U8) (seed : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (pool.Pool E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let r ← pool.Request.placement request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let expected ← pool.Request.task request
    let r1 ← moulin_mpc.task.Task.is expected task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let «at» := alloc.vec.Vec.len request.set
      let i := alloc.vec.Vec.len request.set
      let (key1, at1) ←
        pool.Pool.party_loop { start := 0#usize, «end» := i } key request.set
          «at»
      let i1 := alloc.vec.Vec.len request.set
      let i2 ← i1 - 1#usize
      let last ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          request.set i2
      let i3 := alloc.vec.Vec.len request.set
      let (key2, b) ←
        if at1 < i3
        then let i4 := alloc.vec.Vec.len key1.pairs
             ok (key1, decide (i4 > last))
        else ok (key1, false)
      let r2 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
            key2.group request.group
        let r3 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let b2 ←
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize
              key2.set request.set
          let (t, b3) ←
            if b2
            then ok (key2.tested, decide (key2.tested.row = request.row))
            else ok (key2.tested, false)
          let r4 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s := alloc.vec.Vec.deref key2.pairs
            let s1 := alloc.vec.Vec.deref key2.set
            let b4 ← glaze.session.pairs_apart s s1 key2.id
            let r5 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b4
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s2 := alloc.vec.Vec.deref key2.pairs
              let b5 ← glaze.session.own_apart s2 key2.id
              let r6 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b5
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let a ← pool.Request.seed request
                let s3 := alloc.vec.Vec.deref expected.signers
                let l ← place.Placement.impl.layout val
                let b6 ← moulin_mpc.crs.Crs.holds crs (some a) s3 l
                let r7 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b6
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let a1 := Array.repeat 64#usize 0#u8
                  let hedged ←
                    moulin_core.secret.Secret.new
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) a1
                  let s4 ← lift (Array.to_slice seed)
                  let d ←
                    glaze.session.hedge { key2 with tested := t }
                      glaze.session.step.ENGINE task s4
                  let (a2, deref_mut_back) ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) hedged
                  let (s5, index_mut_back) ←
                    core.array.Array.index_mut (core.ops.index.IndexMutSlice
                      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
                  let (_, s6) ← glaze.draw.Draw.fill d s5
                  let a3 := index_mut_back s6
                  let hedged1 := deref_mut_back a3
                  let a4 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) hedged1
                  let s7 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
                  let v ← moulin_mpc.task.Task.write expected
                  let s8 := alloc.vec.Vec.deref v
                  let i4 ← lift (UScalar.cast .U16 key2.id)
                  let a5 ← lift (core.num.U16.to_le_bytes i4)
                  let s9 ← lift (Array.to_slice a5)
                  let s10 ←
                    lift (Array.to_slice (Array.make 3#usize [ s7, s8, s9 ]))
                  let stream ←
                    glaze.draw.Draw.new (Rust.toStr "glaze/engine-coins") s10
                  let a6 := Array.repeat 64#usize 0#u8
                  let secret ←
                    moulin_core.secret.Secret.new
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) a6
                  let a7 := Array.repeat 64#usize 0#u8
                  let fresh ←
                    moulin_core.secret.Secret.new
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) a7
                  let (a8, deref_mut_back1) ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) secret
                  let (s11, index_mut_back1) ←
                    core.array.Array.index_mut (core.ops.index.IndexMutSlice
                      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a8 ()
                  let (stream1, s12) ← glaze.draw.Draw.fill stream s11
                  let (a9, deref_mut_back2) ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) fresh
                  let (s13, index_mut_back2) ←
                    core.array.Array.index_mut (core.ops.index.IndexMutSlice
                      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a9 ()
                  let (_, s14) ← glaze.draw.Draw.fill stream1 s13
                  let a10 := index_mut_back1 s12
                  let secret1 := deref_mut_back1 a10
                  let a11 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) secret1
                  let s15 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a11
                      ()
                  let a12 := index_mut_back2 s14
                  let fresh1 := deref_mut_back2 a12
                  let a13 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) fresh1
                  let coins ← moulin_mpc.coins.Coins.new s15 a13
                  let v1 ←
                    moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
                  let v2 ← moulin_mpc.coins.Coins.nonce coins expected
                  let y ←
                    lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array
                      (alloc.vec.Vec Std.U8) 1#usize))
                  let ret := alloc.slice.Slice.into_vec y
                  let first ← moulin_mpc.channel.Round.new v1 ret
                  let s16 := alloc.vec.Vec.deref key2.pairs
                  let s17 := alloc.vec.Vec.deref request.set
                  let pairs ← pads.by_place s16 s17 at1
                  let v3 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      U8.Insts.ZeroizeDefaultIsZeroes) pairs
                  let s18 := alloc.vec.Vec.deref v3
                  let keys ← pads.engine_keys s18 at1
                  let r8 ← pool.Request.Insts.CoreCloneClone.clone request
                  let a14 ← pool.Request.seed request
                  let channel ←
                    moulin_mpc.channel.Channel.party expected 0#usize at1 keys
                      (some a14)
                  let p ←
                    pool.Pool.new moulin_mpcengineEngineInst channel coins val
                      request.far (some { pairs, request := r8 })
                  moulin_mpc.session.Party.begin
                    (pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832
                    moulin_mpcengineEngineInst) p first
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec
                    Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort)
                    residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec
                  Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort)
                  residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec
                Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec
              Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [glaze_engine::pool::{glaze_engine::pool::Pool<E>}::coordinator]:
    Source: 'glaze/engine/src/pool.rs' -/
def _root_.glaze_engine.pool.Pool.coordinator
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (request : pool.Request) :
  Result (core.result.Result ((moulin_mpc.session.Coordinator (pool.Pool E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let r ← pool.Request.placement request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let task ← pool.Request.task request
    let bytes ← moulin_mpc.task.Task.write task
    let a ← pool.Request.seed request
    let channel ← moulin_mpc.channel.Channel.coordinator task 0#usize (some a)
    let c ← moulin_mpc.coins.Coins.none
    let pool1 ←
      pool.Pool.new moulin_mpcengineEngineInst channel c val request.far none
    let v ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
    let r1 ← moulin_mpc.channel.Round.silent v
    let c1 ←
      moulin_mpc.session.Coordinator.begin
        (pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832
        moulin_mpcengineEngineInst) pool1 r1
    ok (core.result.Result.Ok (c1, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Coordinator (pool.Pool E)) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

end glaze_engine
