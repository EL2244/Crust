-- Written by code/translate.sh from the crate moulin-block. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinBlock.Types
import Rust.MoulinBlock.Funs.CoreSrcArrayEquality
import Rust.MoulinBlock.Funs.Placement
import Rust.MoulinBlock.Funs.Program
import Rust.MoulinBlock.Funs.Suite
import Rust.MoulinBlock.Funs.Task
import Rust.MoulinBlock.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_block

variable [X : moulin_unaided.Ext]

/-- [moulin_block::block::{impl core::clone::Clone for moulin_block::block::Phase}::clone]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Phase.Insts.CoreCloneClone.clone
  (self : block.Phase) : Result block.Phase := do
  ok self

/-- Trait implementation: [moulin_block::block::{impl core::clone::Clone for moulin_block::block::Phase}]
    Source: 'moulin/block/src/block.rs' -/
@[reducible]
def _root_.moulin_block.block.Phase.Insts.CoreCloneClone : core.clone.Clone block.Phase := {
  clone := block.Phase.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_block::block::{impl core::marker::Copy for moulin_block::block::Phase}]
    Source: 'moulin/block/src/block.rs' -/
@[reducible]
def _root_.moulin_block.block.Phase.Insts.CoreMarkerCopy : core.marker.Copy block.Phase := {
  cloneInst := block.Phase.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_block::block::{impl core::marker::StructuralPartialEq for moulin_block::block::Phase}]
    Source: 'moulin/block/src/block.rs' -/
@[reducible]
def _root_.moulin_block.block.Phase.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq block.Phase := {
}

/-- [moulin_block::block::{impl core::cmp::PartialEq<moulin_block::block::Phase> for moulin_block::block::Phase}::eq]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Phase.Insts.CoreCmpPartialEqPhase.eq
  (self : block.Phase) (other : block.Phase) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | block.Phase.Nonces => ok true
    | block.Phase.Upload => ok true
    | block.Phase.Key => ok true
    | block.Phase.Products => ok true
    | block.Phase.Program => ok true
    | block.Phase.FinalCheck __self_0 =>
      match other with
      | block.Phase.Nonces => ok true
      | block.Phase.Upload => ok true
      | block.Phase.Key => ok true
      | block.Phase.Products => ok true
      | block.Phase.Program => ok true
      | block.Phase.FinalCheck __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | block.Phase.Load => ok true
      | block.Phase.Commit => ok true
      | block.Phase.Open => ok true
    | block.Phase.Load => ok true
    | block.Phase.Commit => ok true
    | block.Phase.Open => ok true
  else ok false

/-- Trait implementation: [moulin_block::block::{impl core::cmp::PartialEq<moulin_block::block::Phase> for moulin_block::block::Phase}]
    Source: 'moulin/block/src/block.rs' -/
@[reducible]
def _root_.moulin_block.block.Phase.Insts.CoreCmpPartialEqPhase : core.cmp.PartialEq block.Phase
  block.Phase := {
  eq := block.Phase.Insts.CoreCmpPartialEqPhase.eq
}

/-- [moulin_block::block::{impl core::cmp::Eq for moulin_block::block::Phase}::assert_fields_are_eq]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Phase.Insts.CoreCmpEq.assert_fields_are_eq
  (self : block.Phase) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_block::block::{impl core::cmp::Eq for moulin_block::block::Phase}]
    Source: 'moulin/block/src/block.rs' -/
@[reducible]
def _root_.moulin_block.block.Phase.Insts.CoreCmpEq : core.cmp.Eq block.Phase := {
  partialEqInst := block.Phase.Insts.CoreCmpPartialEqPhase
  assert_fields_are_eq := block.Phase.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::new]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.new
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (tables1 : tables.Tables S) (channel : moulin_mpc.channel.Channel)
  (task1 : moulin_mpc.task.Task) (params : moulin_core.params.Params)
  («public» : moulin_unaided.share.GroupKey) (order : Std.U64) :
  Result (block.Block E S)
  := do
  let l ← placement.Placement.impl.layout tables1.placement
  let p ← moulin_mpc.prep.Prep.new moulin_mpcenginelongServesInst.EngineInst l
  let gk ← moulin_unaided.share.GroupKey.Insts.CoreCloneClone.clone «public»
  let v ← moulin_unaided.share.GroupKey.key_file «public» order
  let c ← moulin_mpc.coins.Coins.none
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fq)
  let mc ← moulin_mpc.check.MacCheck.idle
  ok
    {
      suite := (),
      channel,
      task := task1,
      phase := block.Phase.Nonces,
      params,
      «public» := gk,
      key_file := v,
      coins := c,
      prep := p,
      toss := none,
      stages := none,
      kept := none,
      mod_p := s,
      mod_q := s1,
      lifted :=
        (alloc.vec.Vec.new
          (moulin_core.secret.Secret
          (alloc.vec.Vec
          moulin_core.field.Fq))),
      check := mc,
      prepared := none
    }

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::opening]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.opening
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (round : Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result moulin_mpc.channel.Round
  := do
  let l ←
    moulin_mpc.prep.Prep.impl.layout moulin_mpcenginelongServesInst.EngineInst
      self.prep
  let i := alloc.vec.Vec.len self.channel.parties.signers
  let fields ←
    moulin_unaided.rounds.batch_opening
      moulin_mpcenginelongServesInst.EngineInst round l i
  moulin_mpc.channel.Round.with_first fields data

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::upload]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.upload
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (block.Block E S))
  := do
  let c ← task.name self.channel self.task landed
  if c.is_party
  then
    let c1 ← moulin_mpc.coins.Coins.derive self.coins c.sid
    let (r, p) ←
      moulin_mpc.prep.Prep.upload moulin_mpcenginelongServesInst.EngineInst
        self.prep crs c c1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        block.Block.opening moulin_mpcenginelongServesInst suiteSuiteInst
          {
            self
              with
              channel := c, phase := block.Phase.Upload, coins := c1, prep := p
          } 1#usize val
      ok (core.result.Result.Ok r1,
        {
          self
            with
            channel := c, phase := block.Phase.Upload, coins := c1, prep := p
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, { self with channel := c, coins := c1, prep := p })
  else
    let r ←
      block.Block.opening moulin_mpcenginelongServesInst suiteSuiteInst
        { self with channel := c, phase := block.Phase.Upload } 1#usize
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r,
      { self with channel := c, phase := block.Phase.Upload })

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::key]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.key
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (block.Block E S))
  := do
  let t ← moulin_mpc.toss.Tosses.keep self.prep.tosses landed 0#usize
  if self.channel.is_party
  then
    let (r, p) ←
      moulin_mpc.prep.Prep.key moulin_mpcenginelongServesInst.EngineInst
        { self.prep with tosses := t } self.channel self.coins landed 1#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        block.Block.opening moulin_mpcenginelongServesInst suiteSuiteInst
          { self with phase := block.Phase.Key, prep := p } 2#usize val
      ok (core.result.Result.Ok r1,
        { self with phase := block.Phase.Key, prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, { self with prep := p })
  else
    let r ←
      block.Block.opening moulin_mpcenginelongServesInst suiteSuiteInst
        {
          self
            with
            phase := block.Phase.Key, prep := { self.prep with tosses := t }
        } 2#usize (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r,
      {
        self
          with
          phase := block.Phase.Key, prep := { self.prep with tosses := t }
      })

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::multiply]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.multiply
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (block.Block E S))
  := do
  let r ← moulin_mpc.toss.Tosses.open self.prep.tosses self.channel landed 1#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if self.channel.is_party
    then
      let (r1, p) ←
        moulin_mpc.prep.Prep.multiply moulin_mpcenginelongServesInst.EngineInst
          self.prep crs self.channel self.coins landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ←
          block.Block.opening moulin_mpcenginelongServesInst suiteSuiteInst
            {
              self
                with
                phase := block.Phase.Products, prep := p, toss := (some val)
            } 3#usize val1
        ok (core.result.Result.Ok r2,
          {
            self
              with
              phase := block.Phase.Products, prep := p, toss := (some val)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, { self with prep := p, toss := (some val) })
    else
      let r1 ←
        block.Block.opening moulin_mpcenginelongServesInst suiteSuiteInst
          { self with phase := block.Phase.Products, toss := (some val) }
          3#usize (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      ok (core.result.Result.Ok r1,
        { self with phase := block.Phase.Products, toss := (some val) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::lift_attempt]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.lift_attempt
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (a : Std.Usize)
  (rows : moulin_unaided.online.AttemptRows)
  (zero : Slice moulin_core.field.Fp)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (block.Block E S)
    × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← lift (UScalar.cast .U16 a)
  let number ← 2#u16 * i
  let r ←
    moulin_mpc.coins.Coins.impl.dither self.coins number self.channel.digest
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let g ← Array.index_usize self.params.dithers 0#usize
    let i1 ← moulin_core.fips.LEN_L
    let first ← moulin_core.gauss.sample val g i1
    let i2 ← number + 1#u16
    let r1 ←
      moulin_mpc.coins.Coins.impl.dither self.coins i2 self.channel.digest
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let g1 ← Array.index_usize self.params.dithers 1#usize
      let i3 ← moulin_core.fips.LEN_K
      let second ← moulin_core.gauss.sample val1 g1 i3
      let m ← moulin_core.fips.PublicKey.impl.matrix self.public.key
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) first
      let s := alloc.vec.Vec.deref v
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) second
      let s1 := alloc.vec.Vec.deref v1
      let (y, sent) ←
        moulin_unaided.batch.lifting.hide_commitment self.params m rows zero s
          s1
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) sent
      let s2 := alloc.vec.Vec.deref v2
      let values1 ←
        alloc.vec.Vec.extend_from_slice
          moulin_core.field.Fp.Insts.CoreCloneClone values s2
      let v3 ← alloc.vec.Vec.push self.lifted y
      ok (core.result.Result.Ok (), { self with lifted := v3 }, values1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r2, self, values)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self, values)

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::loading]: loop body 0:
    Source: 'moulin/block/src/block.rs' -/
@[rust_loop_body]
def _root_.moulin_block.block.Block.loading_loop.body
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (v : alloc.vec.Vec (Std.Usize × moulin_unaided.online.AttemptRows))
  (zeros : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (self : block.Block E S)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (drawn : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (block.Block E S) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) × Bool)
    ((block.Block E S) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, values, drawn))
  | some k =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) zeros
    let i ← moulin_core.dist.COORDINATES * k
    let i1 ← k + 1#usize
    let i2 ← moulin_core.dist.COORDINATES * i1
    let zero ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v1 { start := i, «end» := i2 }
    let (i3, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_unaided.online.AttemptRows)) v k
    let (_, ar) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_unaided.online.AttemptRows)) v k
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let (r, self1, v3) ←
      block.Block.lift_attempt moulin_mpcenginelongServesInst suiteSuiteInst
        self i3 ar zero v2
    let b ← core.result.Result.is_ok r
    let values1 := deref_mut_back v3
    ok (cont (iter1, self1, values1, drawn && b))

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::loading]: loop 0:
    Source: 'moulin/block/src/block.rs' -/
@[rust_loop]
def _root_.moulin_block.block.Block.loading_loop
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (iter : core.ops.range.Range Std.Usize) (self : block.Block E S)
  (v : alloc.vec.Vec (Std.Usize × moulin_unaided.online.AttemptRows))
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (zeros : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (drawn : Bool) :
  Result ((block.Block E S) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × Bool)
  := do
  loop
    (fun (iter1, self1, values1, drawn1) => block.Block.loading_loop.body
      moulin_mpcenginelongServesInst suiteSuiteInst v zeros iter1 self1 values1
      drawn1)
    (iter, self, values, drawn)

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::loading]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.loading
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (kept : moulin_unaided.batch.program.Kept) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) moulin_mpc.error.Abort) ×
    (block.Block E S))
  := do
  let count := alloc.vec.Vec.len kept.attempts
  let i ← moulin_unaided.online.PACKED
  let i1 ← i * count
  let i2 ← moulin_unaided.placement.KEY_WITH_MACS
  let i3 ← i2 + i1
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i3
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let f ←
    moulin_mpc.parties.Parties.lagrange
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.channel.parties
      self.channel.place
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mod_p
  let s := alloc.vec.Vec.deref v1
  let s1 ← moulin_unaided.load.opened_share f s kept.loaded
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 := alloc.vec.Vec.deref v2
  let values1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values s2
  let s3 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let f1 ←
    moulin_mpc.parties.Parties.lagrange
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self.channel.parties
      self.channel.place
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.mod_q
  let s4 := alloc.vec.Vec.deref v3
  let s5 ← moulin_unaided.load.signing_share f1 s4
  let (v4, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s5
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
  let s7 ← moulin_unaided.binding.pad_key_share self.channel s6
  let i4 ← moulin_core.dist.COORDINATES * count
  let v5 ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i4
  let zeros ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
  let (v6, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) zeros
  let (s8, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
  let s9 ← moulin_unaided.binding.pad_nonces self.channel s8
  let v7 := deref_mut_back3 s9
  let zeros1 := deref_mut_back2 v7
  let v8 := deref_mut_back1 s7
  let s10 := deref_mut_back v8
  let (self1, values2, drawn) ←
    block.Block.loading_loop moulin_mpcenginelongServesInst suiteSuiteInst
      { start := 0#usize, «end» := count }
      { self with mod_p := s3, mod_q := s10 } kept.attempts values1 zeros1 true
  let c ← moulin_mpc.coins.Coins.erase self1.coins moulin_mpc.coins.Key.Dither
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.OutOfTurn drawn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (v9, deref_mut_back4) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values2
    let (s11, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v9)
    let s12 ← moulin_unaided.binding.pad_loading self1.channel s11
    let v10 := deref_mut_back5 s12
    let values3 := deref_mut_back4 v10
    let v11 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values3
    let s13 := alloc.vec.Vec.deref v11
    let v12 ←
      moulin_core.pack.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s13
    ok (core.result.Result.Ok v12, { self1 with coins := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self1 with coins := c })

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::load]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.load
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (block.Block E S))
  := do
  let (o, o1) := core.option.Option.take self.kept
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if self.channel.is_party
    then
      let (r1, self1) ←
        block.Block.loading moulin_mpcenginelongServesInst suiteSuiteInst
          { self with kept := o1 } val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let data ←
          alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) val1
        let i := alloc.vec.Vec.len val.attempts
        let i1 ← moulin_unaided.online.PACKED
        let i2 ← i1 * i
        let i3 ← moulin_unaided.placement.KEY_WITH_MACS
        let i4 ← i3 + i2
        let field ← moulin_mpc.wire.Field.values i4
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ field ] : Array
            moulin_mpc.wire.Field 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let r2 ← moulin_mpc.channel.Round.with_first ret data
        ok (core.result.Result.Ok r2,
          { self1 with phase := block.Phase.Load, kept := (some val) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    else
      let i := alloc.vec.Vec.len val.attempts
      let i1 ← moulin_unaided.online.PACKED
      let i2 ← i1 * i
      let i3 ← moulin_unaided.placement.KEY_WITH_MACS
      let i4 ← i3 + i2
      let field ← moulin_mpc.wire.Field.values i4
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ field ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let r1 ←
        moulin_mpc.channel.Round.with_first ret (alloc.vec.Vec.new
          (alloc.vec.Vec Std.U8))
      ok (core.result.Result.Ok r1,
        { self with phase := block.Phase.Load, kept := (some val) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with kept := o1 })

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::final_check]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.final_check
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (round : Std.Usize) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (block.Block E S))
  := do
  if round = moulin_mpc.prep.CHECK_ROUNDS
  then block.Block.load moulin_mpcenginelongServesInst suiteSuiteInst self
  else
    let (r, p, c) ←
      moulin_mpc.prep.Prep.final_check
        moulin_mpcenginelongServesInst.EngineInst self.prep round crs
        self.channel self.coins landed
    ok (r,
      {
        self
          with
          phase := (block.Phase.FinalCheck round), coins := c, prep := p
      })

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::run_program]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.run_program
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (block.Block E S))
  := do
  let (o, o1) := core.option.Option.take self.stages
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, val1, p) ← program.BlockProgram.stage val self.prep.program
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      if val2
      then
        let r2 ←
          moulin_mpc.prep.Prep.opening
            moulin_mpcenginelongServesInst.EngineInst
            { self.prep with program := p } self.channel
        ok (core.result.Result.Ok r2,
          {
            self
              with
              phase := block.Phase.Program,
              prep := { self.prep with program := p },
              stages := (some val1)
          })
      else
        let k ← program.BlockProgram.keep val1 p
        block.Block.final_check moulin_mpcenginelongServesInst suiteSuiteInst
          {
            self
              with
              prep := { self.prep with program := p },
              stages := o1,
              kept := (some k)
          } 0#usize crs landed
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2,
        { self with prep := { self.prep with program := p }, stages := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with stages := o1 })

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::start_program]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.start_program
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (tables1 : tables.Tables S)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (block.Block E S))
  := do
  let (r, p) ←
    moulin_mpc.prep.Prep.take_products
      moulin_mpcenginelongServesInst.EngineInst self.prep self.channel landed
      0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, o1) := core.option.Option.take self.toss
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r2, program1) ←
        program.BlockProgram.new p.program tables1.placement tables1.mixer val
          self.params
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        block.Block.run_program moulin_mpcenginelongServesInst suiteSuiteInst
          {
            self
              with
              prep := { p with program := program1 },
              toss := o1,
              stages := (some val1)
          } tables1.crs landed
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r3,
          { self with prep := { p with program := program1 }, toss := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, { self with prep := p, toss := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with prep := p })

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::attempts]: loop body 0:
    Source: 'moulin/block/src/block.rs' -/
@[rust_loop_body]
def _root_.moulin_block.block.Block.attempts_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Option moulin_unaided.online.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option moulin_unaided.online.Attempt))) (alloc.vec.Vec (Option
    moulin_unaided.online.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done attempts)
  | some _ =>
    let attempts1 ← alloc.vec.Vec.push attempts none
    ok (cont (iter1, attempts1))

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::attempts]: loop 0:
    Source: 'moulin/block/src/block.rs' -/
@[rust_loop]
def _root_.moulin_block.block.Block.attempts_loop0
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Option moulin_unaided.online.Attempt)) :
  Result (alloc.vec.Vec (Option moulin_unaided.online.Attempt))
  := do
  loop
    (fun (iter1, attempts1) => block.Block.attempts_loop0.body iter1 attempts1)
    (iter, attempts)

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::attempts]: loop body 1:
    Source: 'moulin/block/src/block.rs' -/
@[rust_loop_body]
def _root_.moulin_block.block.Block.attempts_loop1.body
  {E : Type} {S : Type} (sums : Slice moulin_core.field.Fp)
  (rows : alloc.vec.Vec (Std.Usize × moulin_unaided.online.AttemptRows))
  (self : block.Block E S)
  (attempts : alloc.vec.Vec (Option moulin_unaided.online.Attempt)) :
  Result (ControlFlow ((alloc.vec.Vec (Std.Usize ×
    moulin_unaided.online.AttemptRows)) × (block.Block E S) × (alloc.vec.Vec
    (Option moulin_unaided.online.Attempt))) ((alloc.vec.Vec (Option
    moulin_unaided.online.Attempt)) × (block.Block E S)))
  := do
  let (o, rows1) ← alloc.vec.Vec.pop Global rows
  match o with
  | none => ok (done (attempts, self))
  | some p =>
    let (number, own) := p
    let i := alloc.vec.Vec.len rows1
    let i1 ← moulin_unaided.online.PACKED
    let i2 ← i1 * i
    let i3 ← moulin_unaided.placement.KEY_WITH_MACS
    let «at» ← i3 + i2
    let (o1, v) ← alloc.vec.Vec.pop Global self.lifted
    let y ←
      match o1 with
      | none =>
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          moulin_core.field.Fq)
      | some y1 => ok y1
    let i4 ← moulin_unaided.online.PACKED
    let i5 ← «at» + i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) sums { start := «at», «end» := i5 }
    let a ← moulin_unaided.batch.lifting.attempt self.params own y s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        moulin_unaided.online.Attempt)) attempts number
    let attempts1 := index_mut_back (some a)
    ok (cont (rows1, { self with lifted := v }, attempts1))

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::attempts]: loop 1:
    Source: 'moulin/block/src/block.rs' -/
@[rust_loop]
def _root_.moulin_block.block.Block.attempts_loop1
  {E : Type} {S : Type}
  (rows : alloc.vec.Vec (Std.Usize × moulin_unaided.online.AttemptRows))
  (self : block.Block E S) (sums : Slice moulin_core.field.Fp)
  (attempts : alloc.vec.Vec (Option moulin_unaided.online.Attempt)) :
  Result ((alloc.vec.Vec (Option moulin_unaided.online.Attempt)) × (block.Block
    E S))
  := do
  loop
    (fun (rows1, self1, attempts1) => block.Block.attempts_loop1.body sums
      rows1 self1 attempts1)
    (rows, self, attempts)

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::attempts]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.attempts
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S)
  (rows : alloc.vec.Vec (Std.Usize × moulin_unaided.online.AttemptRows))
  (sums : Slice moulin_core.field.Fp) :
  Result ((alloc.vec.Vec (Option moulin_unaided.online.Attempt)) × (block.Block
    E S))
  := do
  let p ← suiteSuiteInst.PROFILE
  let attempts ←
    block.Block.attempts_loop0 { start := 0#usize, «end» := p.attempts }
      (alloc.vec.Vec.new (Option moulin_unaided.online.Attempt))
  block.Block.attempts_loop1 rows self sums attempts

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::check_key]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.check_key
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (block.Block E S))
  := do
  let sums ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let (o, o1) := core.option.Option.take self.kept
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref sums
    let o2 ← moulin_unaided.load.key_claims val.loaded s
    let y ←
      lift (Std.Array.to_slice
        (Array.make 1#usize [ (o2, alloc.vec.Vec.new moulin_core.field.Fp) ] :
        Array (moulin_mpc.mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s1 := alloc.vec.Vec.deref sums
    let (attempts, self1) ←
      block.Block.attempts moulin_mpcenginelongServesInst suiteSuiteInst
        { self with kept := o1 } val.attempts s1
    let r1 ←
      moulin_mpc.check.MacCheck.commit self1.channel self1.coins
        (Array.make 2#usize [
          moulin_mpc.labels.Echo.LoadCommit, moulin_mpc.labels.Echo.LoadOpen
          ]) ret
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (mac_check, round) := val1
      let c ←
        moulin_mpc.coins.Coins.erase self1.coins moulin_mpc.coins.Key.Check
      let s2 := alloc.vec.Vec.deref sums
      let loaded ←
        moulin_unaided.batch.lifting.loaded self1.public.key self1.params s2
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self1.mod_q
      let s3 := alloc.vec.Vec.deref v
      let v1 ←
        alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s3
      let key_share ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v1
      let channel ← moulin_mpc.channel.Channel.kept self1.channel
      let s4 := alloc.vec.Vec.deref self1.key_file
      let key_file ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
      let p ←
        moulin_unaided.sign.Prepared.from_parts channel loaded key_share
          key_file attempts
      ok (core.result.Result.Ok round,
        {
          self1
            with
            phase := block.Phase.Commit,
            coins := c,
            check := mac_check,
            prepared := (some p)
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with kept := o1 })

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::ready]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.ready
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (block.Block E S))
  := do
  let (r, mc) ← moulin_mpc.check.MacCheck.settle self.check self.channel landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let c ← moulin_mpc.channel.Channel.kept self.channel
    match self.prepared with
    | none =>
      ok (core.result.Result.Err moulin_mpc.error.Abort.OutOfTurn,
        { self with check := mc })
    | some value =>
      let (_, channel_mut_back) ←
        moulin_unaided.sign.Prepared.channel_mut value
      let value1 := channel_mut_back c
      ok (core.result.Result.Ok moulin_mpc.session.Next.Done,
        { self with check := mc, prepared := (some value1) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.session.Next (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with check := mc })

/-- [moulin_block::block::{impl moulin_mpc::session::Session<moulin_block::tables::Tables<S>, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_block::block::Block<E, S>}::coordinator_result]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.coordinator_result
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) :
  Result ((core.result.Result moulin_unaided.sign.Prepared
    moulin_mpc.error.Abort) × (block.Block E S))
  := do
  let (o, o1) := core.option.Option.take self.prepared
  let r ← moulin_mpc.error.due o
  ok (r, { self with prepared := o1 })

/-- [moulin_block::block::{impl moulin_mpc::session::Session<moulin_block::tables::Tables<S>, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_block::block::Block<E, S>}::party_result]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.party_result
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) :
  Result ((core.result.Result moulin_unaided.sign.Prepared
    moulin_mpc.error.Abort) × (block.Block E S))
  := do
  let (o, o1) := core.option.Option.take self.prepared
  let r ← moulin_mpc.error.due o
  ok (r, { self with prepared := o1 })

/-- [moulin_block::block::{impl moulin_mpc::session::Session<moulin_block::tables::Tables<S>, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_block::block::Block<E, S>}::hand_out]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.hand_out
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := alloc.vec.Vec.len self.channel.parties.signers
  moulin_mpc.prep.Prep.hand_out moulin_mpcenginelongServesInst.EngineInst
    self.prep i sums

/-- [moulin_block::block::{impl moulin_mpc::session::Session<moulin_block::tables::Tables<S>, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_block::block::Block<E, S>}::step]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.step
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (tables1 : tables.Tables S)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (block.Block E S))
  := do
  match self.phase with
  | block.Phase.Nonces =>
    let (r, self1) ←
      block.Block.upload moulin_mpcenginelongServesInst suiteSuiteInst self
        tables1.crs landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  | block.Phase.Upload =>
    let (r, self1) ←
      block.Block.key moulin_mpcenginelongServesInst suiteSuiteInst self landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  | block.Phase.Key =>
    let (r, self1) ←
      block.Block.multiply moulin_mpcenginelongServesInst suiteSuiteInst self
        tables1.crs landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  | block.Phase.Products =>
    let (r, self1) ←
      block.Block.start_program moulin_mpcenginelongServesInst suiteSuiteInst
        self tables1 landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  | block.Phase.Program =>
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let s := alloc.vec.Vec.deref v
    let p ← moulin_mpc.program.Program.receive self.prep.program s
    let (r, self1) ←
      block.Block.run_program moulin_mpcenginelongServesInst suiteSuiteInst
        { self with prep := { self.prep with program := p } } tables1.crs
        landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  | block.Phase.FinalCheck round =>
    let i ← round + 1#usize
    let (r, self1) ←
      block.Block.final_check moulin_mpcenginelongServesInst suiteSuiteInst
        self i tables1.crs landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  | block.Phase.Load =>
    let (r, self1) ←
      block.Block.check_key moulin_mpcenginelongServesInst suiteSuiteInst self
        landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  | block.Phase.Commit =>
    let s ← lift (Array.to_slice (Std.Array.empty moulin_mpc.wire.Field))
    let (round, mc) ← moulin_mpc.check.MacCheck.impl.open self.check landed s
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round),
      { self with phase := block.Phase.Open, check := mc })
  | block.Phase.Open =>
    block.Block.ready moulin_mpcenginelongServesInst suiteSuiteInst self landed

/-- [moulin_block::block::{impl moulin_mpc::session::Session<moulin_block::tables::Tables<S>, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_block::block::Block<E, S>}::served]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.served
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) (tables1 : tables.Tables S) :
  Result Bool
  := do
  let l ←
    moulin_mpc.prep.Prep.impl.layout moulin_mpcenginelongServesInst.EngineInst
      self.prep
  moulin_unaided.prepare.expanded tables1.crs self.channel l

/-- [moulin_block::block::{impl moulin_mpc::session::Session<moulin_block::tables::Tables<S>, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_block::block::Block<E, S>}::channel]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.channel
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (self : block.Block E S) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel →
    block.Block E S))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- Trait implementation: [moulin_block::block::{impl moulin_mpc::session::Session<moulin_block::tables::Tables<S>, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_block::block::Block<E, S>}]
    Source: 'moulin/block/src/block.rs' -/
@[reducible]
def _root_.moulin_block.block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared {E : Type}
  {S : Type} (moulin_mpcenginelongServesInst : moulin_mpc.engine.long.Serves E)
  (suiteSuiteInst : suite.Suite S) : moulin_mpc.session.Session (block.Block E
  S) (tables.Tables S) moulin_unaided.sign.Prepared
  moulin_unaided.sign.Prepared := {
  channel :=
    block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.channel
    moulin_mpcenginelongServesInst suiteSuiteInst
  served :=
    block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.served
    moulin_mpcenginelongServesInst suiteSuiteInst
  step := block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.step
    moulin_mpcenginelongServesInst suiteSuiteInst
  hand_out :=
    block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.hand_out
    moulin_mpcenginelongServesInst suiteSuiteInst
  party_result :=
    block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.party_result
    moulin_mpcenginelongServesInst suiteSuiteInst
  coordinator_result :=
    block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.coordinator_result
    moulin_mpcenginelongServesInst suiteSuiteInst
}

/-- [moulin_block::block::admit]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.admit
  {S : Type} (suiteSuiteInst : suite.Suite S)
  (committee : moulin_unaided.committee.Committee)
  (key : moulin_unaided.share.GroupKey) (task1 : moulin_mpc.task.Task) :
  Result (core.result.Result moulin_core.params.Params moulin_mpc.error.Abort)
  := do
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
      task1.name (some key.name)
  let named : Bool ←
    if b
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
        task1.committee key.committee
    else ok false
  let b1 : Bool ←
    if named
    then
      do
      let i ← lift (UScalar.cast .Usize task1.attempts)
      let p ← suiteSuiteInst.PROFILE
      ok (i = p.attempts)
    else ok false
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref task1.signers
    suite.serving committee key s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_core.params.Params (core.convert.FromSame moulin_mpc.error.Abort)
      residual

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::coordinator]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.coordinator
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (tables1 : tables.Tables S) (committee : moulin_unaided.committee.Committee)
  (key : moulin_unaided.share.GroupKey) (signers : Slice Std.U8) :
  Result (core.result.Result ((moulin_mpc.session.Coordinator (block.Block E
    S)) × (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let signers1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 signers
  let p ← suiteSuiteInst.PROFILE
  let attempts ← lift (UScalar.cast .U8 p.attempts)
  let r ←
    block.admit suiteSuiteInst committee key
      {
        design := moulin_unaided.labels.NAME,
        kind := moulin_mpc.task.Kind.Batch,
        attempts,
        committee := key.committee,
        signers := signers1,
        «name» := (some key.name),
        resharing := none
      }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let bytes ←
      task.write
        {
          design := moulin_unaided.labels.NAME,
          kind := moulin_mpc.task.Kind.Batch,
          attempts,
          committee := key.committee,
          signers := signers1,
          «name» := (some key.name),
          resharing := none
        }
    let t ←
      moulin_mpc.task.Task.Insts.CoreCloneClone.clone
        {
          design := moulin_unaided.labels.NAME,
          kind := moulin_mpc.task.Kind.Batch,
          attempts,
          committee := key.committee,
          signers := signers1,
          «name» := (some key.name),
          resharing := none
        }
    let channel ←
      moulin_mpc.channel.Channel.coordinator t 0#usize (some key.crs_seed)
    let i ← moulin_unaided.committee.Committee.order committee
    let block1 ←
      block.Block.new moulin_mpcenginelongServesInst suiteSuiteInst tables1
        channel
        {
          design := moulin_unaided.labels.NAME,
          kind := moulin_mpc.task.Kind.Batch,
          attempts,
          committee := key.committee,
          signers := signers1,
          «name» := (some key.name),
          resharing := none
        } val key i
    let v ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
    let r1 ← moulin_mpc.channel.Round.silent v
    let c ←
      moulin_mpc.session.Coordinator.begin
        (block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared
        moulin_mpcenginelongServesInst suiteSuiteInst) block1 r1
    ok (core.result.Result.Ok (c, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Coordinator (block.Block E S)) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::start]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.start
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (tables1 : tables.Tables S) (identity : moulin_unaided.committee.Identity)
  (share : moulin_unaided.share.Share) (task1 : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (block.Block E S)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let r ← task.admit task1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← moulin_unaided.committee.Identity.coin_secret identity
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let coins ← moulin_mpc.coins.Coins.new s1 fresh
    let c ← moulin_unaided.share.Share.impl.committee share
    let gk ← moulin_unaided.share.Share.group_key share
    let r1 ← block.admit suiteSuiteInst c gk val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← moulin_unaided.share.Share.impl.index share
      let r2 ← moulin_mpc.task.Task.place val i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let c1 ← moulin_unaided.share.Share.impl.committee share
        let r3 ← moulin_unaided.committee.Committee.place_of c1 identity
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i1 ← val3 + 1#usize
          let i2 ← moulin_unaided.share.Share.impl.index share
          let i3 ← lift (UScalar.cast .Usize i2)
          let r4 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task (i1 = i3)
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v1 ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
            let v2 ← task.parts val
            let s2 := alloc.vec.Vec.deref v2
            let v3 ← moulin_mpc.coins.Coins.nonce_of coins s2
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ v3 ] : Array
                (alloc.vec.Vec Std.U8) 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let first ← moulin_mpc.channel.Round.new v1 ret
            let s3 := alloc.vec.Vec.deref val.signers
            let i4 := alloc.vec.Vec.len val.signers
            let keys ← moulin_unaided.share.Share.keys_for share s3 i4
            let gk1 ← moulin_unaided.share.Share.group_key share
            let a ← moulin_unaided.share.GroupKey.impl.crs_seed gk1
            let s4 := alloc.vec.Vec.deref val.signers
            let l ← placement.Placement.impl.layout tables1.placement
            let b ← moulin_mpc.crs.Crs.holds tables1.crs (some a) s4 l
            let r5 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let t ← moulin_mpc.task.Task.Insts.CoreCloneClone.clone val
              let channel ←
                moulin_mpc.channel.Channel.party t 0#usize val2 keys (some a)
              let gk2 ← moulin_unaided.share.Share.group_key share
              let c2 ← moulin_unaided.share.Share.impl.committee share
              let i5 ← moulin_unaided.committee.Committee.order c2
              let block1 ←
                block.Block.new moulin_mpcenginelongServesInst suiteSuiteInst
                  tables1 channel val val1 gk2 i5
              let s5 ← moulin_unaided.share.Share.impl.mod_p share
              let v4 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s5
              let s6 := alloc.vec.Vec.deref v4
              let v5 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fp.Insts.CoreCloneClone s6
              let s7 ←
                moulin_core.secret.Secret.new
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
              let s8 ← moulin_unaided.share.Share.impl.mod_q share
              let v6 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s8
              let s9 := alloc.vec.Vec.deref v6
              let v7 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fq.Insts.CoreCloneClone s9
              let s10 ←
                moulin_core.secret.Secret.new
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v7
              moulin_mpc.session.Party.begin
                (block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared
                moulin_mpcenginelongServesInst suiteSuiteInst)
                { block1 with coins, mod_p := s7, mod_q := s10 } first
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((moulin_mpc.session.Party (block.Block E S)) × (alloc.vec.Vec
                Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((moulin_mpc.session.Party (block.Block E S)) × (alloc.vec.Vec
              Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((moulin_mpc.session.Party (block.Block E S)) × (alloc.vec.Vec
            Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((moulin_mpc.session.Party (block.Block E S)) × (alloc.vec.Vec
          Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party (block.Block E S)) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Party (block.Block E S)) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_block::block::{moulin_block::block::Block<E, S>}::party]:
    Source: 'moulin/block/src/block.rs' -/
def _root_.moulin_block.block.Block.party
  {E : Type} {S : Type} (moulin_mpcenginelongServesInst :
  moulin_mpc.engine.long.Serves E) (suiteSuiteInst : suite.Suite S)
  (tables1 : tables.Tables S) (identity : moulin_unaided.committee.Identity)
  (share : moulin_unaided.share.Share) (task1 : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (block.Block E S)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let started ←
    block.Block.start moulin_mpcenginelongServesInst suiteSuiteInst tables1
      identity share task1 fresh
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) fresh
  ok started

end moulin_block
