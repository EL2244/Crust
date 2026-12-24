-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.BatchLifting
import Rust.MoulinUnaided.Funs.BatchProgram
import Rust.MoulinUnaided.Funs.Binding
import Rust.MoulinUnaided.Funs.Committee
import Rust.MoulinUnaided.Funs.CoreSrcArrayEquality
import Rust.MoulinUnaided.Funs.Labels
import Rust.MoulinUnaided.Funs.Load
import Rust.MoulinUnaided.Funs.Online
import Rust.MoulinUnaided.Funs.Placement
import Rust.MoulinUnaided.Funs.Prepare
import Rust.MoulinUnaided.Funs.Rounds
import Rust.MoulinUnaided.Funs.Secret
import Rust.MoulinUnaided.Funs.Share
import Rust.MoulinUnaided.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::batch::NONCE]
    Source: 'moulin/unaided/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.batch.NONCE : Result Std.Usize := do
  let i ← moulin_core.fips.LEN_L
  let i1 ← moulin_core.fips.LEN_K
  i + i1

/-- [moulin_unaided::batch::{impl core::clone::Clone for moulin_unaided::batch::Phase}::clone]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Phase.Insts.CoreCloneClone.clone
  (self : batch.Phase) : Result batch.Phase := do
  ok self

/-- Trait implementation: [moulin_unaided::batch::{impl core::clone::Clone for moulin_unaided::batch::Phase}]
    Source: 'moulin/unaided/src/batch.rs' -/
@[reducible]
def _root_.moulin_unaided.batch.Phase.Insts.CoreCloneClone : core.clone.Clone batch.Phase := {
  clone := batch.Phase.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_unaided::batch::{impl core::marker::Copy for moulin_unaided::batch::Phase}]
    Source: 'moulin/unaided/src/batch.rs' -/
@[reducible]
def _root_.moulin_unaided.batch.Phase.Insts.CoreMarkerCopy : core.marker.Copy batch.Phase := {
  cloneInst := batch.Phase.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_unaided::batch::{impl core::marker::StructuralPartialEq for moulin_unaided::batch::Phase}]
    Source: 'moulin/unaided/src/batch.rs' -/
@[reducible]
def _root_.moulin_unaided.batch.Phase.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq batch.Phase := {
}

/-- [moulin_unaided::batch::{impl core::cmp::PartialEq<moulin_unaided::batch::Phase> for moulin_unaided::batch::Phase}::eq]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Phase.Insts.CoreCmpPartialEqPhase.eq
  (self : batch.Phase) (other : batch.Phase) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | batch.Phase.Nonces => ok true
    | batch.Phase.Upload => ok true
    | batch.Phase.Key => ok true
    | batch.Phase.Products => ok true
    | batch.Phase.Program => ok true
    | batch.Phase.FinalCheck __self_0 =>
      match other with
      | batch.Phase.Nonces => ok true
      | batch.Phase.Upload => ok true
      | batch.Phase.Key => ok true
      | batch.Phase.Products => ok true
      | batch.Phase.Program => ok true
      | batch.Phase.FinalCheck __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | batch.Phase.Load => ok true
      | batch.Phase.Commit => ok true
      | batch.Phase.Open => ok true
    | batch.Phase.Load => ok true
    | batch.Phase.Commit => ok true
    | batch.Phase.Open => ok true
  else ok false

/-- Trait implementation: [moulin_unaided::batch::{impl core::cmp::PartialEq<moulin_unaided::batch::Phase> for moulin_unaided::batch::Phase}]
    Source: 'moulin/unaided/src/batch.rs' -/
@[reducible]
impl_def batch.Phase.Insts.CoreCmpPartialEqPhase : core.cmp.PartialEq
  batch.Phase batch.Phase := {
  eq := batch.Phase.Insts.CoreCmpPartialEqPhase.eq
  ne := core.cmp.PartialEq.ne.trait_default
    batch.Phase.Insts.CoreCmpPartialEqPhase
}

/-- [moulin_unaided::batch::{impl core::cmp::Eq for moulin_unaided::batch::Phase}::assert_fields_are_eq]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Phase.Insts.CoreCmpEq.assert_fields_are_eq
  (self : batch.Phase) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_unaided::batch::{impl core::cmp::Eq for moulin_unaided::batch::Phase}]
    Source: 'moulin/unaided/src/batch.rs' -/
@[reducible]
def _root_.moulin_unaided.batch.Phase.Insts.CoreCmpEq : core.cmp.Eq batch.Phase := {
  partialEqInst := batch.Phase.Insts.CoreCmpPartialEqPhase
  assert_fields_are_eq := batch.Phase.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::new]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.new
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (channel : moulin_mpc.channel.Channel) (attempts : Std.U8)
  (params : moulin_core.params.Params) («public» : share.GroupKey)
  (order : Std.U64) :
  Result (batch.Batch E)
  := do
  let i ← lift (UScalar.cast .Usize attempts)
  let placement1 ← placement.Placement.batch i
  let l ← placement.Placement.impl.layout placement1
  let p ← moulin_mpc.prep.Prep.new moulin_mpcengineEngineInst l
  let gk ← share.GroupKey.Insts.CoreCloneClone.clone «public»
  let v ← share.GroupKey.key_file «public» order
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
      channel,
      phase := batch.Phase.Nonces,
      placement := placement1,
      params,
      «public» := gk,
      key_file := v,
      coins := c,
      prep := p,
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

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::opening]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.opening
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (round : Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result moulin_mpc.channel.Round
  := do
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let i := alloc.vec.Vec.len self.channel.parties.signers
  let fields ← rounds.batch_opening moulin_mpcengineEngineInst round l i
  moulin_mpc.channel.Round.with_first fields data

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::upload]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.upload
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (crs : moulin_mpc.crs.Crs) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (batch.Batch E))
  := do
  if self.channel.is_party
  then
    let c ← moulin_mpc.coins.Coins.derive self.coins self.channel.sid
    let (r, p) ←
      moulin_mpc.prep.Prep.upload moulin_mpcengineEngineInst self.prep crs
        self.channel c
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        batch.Batch.opening moulin_mpcengineEngineInst
          { self with phase := batch.Phase.Upload, coins := c, prep := p }
          1#usize val
      ok (core.result.Result.Ok r1,
        { self with phase := batch.Phase.Upload, coins := c, prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, { self with coins := c, prep := p })
  else
    let r ←
      batch.Batch.opening moulin_mpcengineEngineInst
        { self with phase := batch.Phase.Upload } 1#usize (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r, { self with phase := batch.Phase.Upload })

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::key]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.key
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (batch.Batch E))
  := do
  let t ← moulin_mpc.toss.Tosses.keep self.prep.tosses landed 0#usize
  if self.channel.is_party
  then
    let (r, p) ←
      moulin_mpc.prep.Prep.key moulin_mpcengineEngineInst
        { self.prep with tosses := t } self.channel self.coins landed 1#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        batch.Batch.opening moulin_mpcengineEngineInst
          { self with phase := batch.Phase.Key, prep := p } 2#usize val
      ok (core.result.Result.Ok r1,
        { self with phase := batch.Phase.Key, prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, { self with prep := p })
  else
    let r ←
      batch.Batch.opening moulin_mpcengineEngineInst
        {
          self
            with
            phase := batch.Phase.Key, prep := { self.prep with tosses := t }
        } 2#usize (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r,
      {
        self
          with
          phase := batch.Phase.Key, prep := { self.prep with tosses := t }
      })

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::multiply]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.multiply
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (batch.Batch E))
  := do
  if self.channel.is_party
  then
    let (r, p) ←
      moulin_mpc.prep.Prep.multiply moulin_mpcengineEngineInst self.prep crs
        self.channel self.coins landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        batch.Batch.opening moulin_mpcengineEngineInst
          { self with phase := batch.Phase.Products, prep := p } 3#usize val
      ok (core.result.Result.Ok r1,
        { self with phase := batch.Phase.Products, prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, { self with prep := p })
  else
    let r ←
      batch.Batch.opening moulin_mpcengineEngineInst
        { self with phase := batch.Phase.Products } 3#usize (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r, { self with phase := batch.Phase.Products })

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::lift_attempt]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.lift_attempt
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (a : Std.Usize) (rows : online.AttemptRows)
  (zero : Slice moulin_core.field.Fp)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (batch.Batch E) ×
    (alloc.vec.Vec moulin_core.field.Fp))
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
        batch.lifting.hide_commitment self.params m rows zero s s1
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

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::loading]: loop body 0:
    Source: 'moulin/unaided/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.Batch.loading_loop.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (v : alloc.vec.Vec (Std.Usize × online.AttemptRows))
  (zeros : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch E)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (drawn : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (batch.Batch E) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) × Bool)
    ((batch.Batch E) × (moulin_core.secret.Secret (alloc.vec.Vec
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
    let i ← batch.NONCE
    let i1 ← i * k
    let i2 ← k + 1#usize
    let i3 ← batch.NONCE
    let i4 ← i3 * i2
    let zero ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v1 { start := i1, «end» := i4 }
    let (i5, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        online.AttemptRows)) v k
    let (_, ar) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        online.AttemptRows)) v k
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let (r, self1, v3) ←
      batch.Batch.lift_attempt moulin_mpcengineEngineInst self i5 ar zero v2
    let b ← core.result.Result.is_ok r
    let values1 := deref_mut_back v3
    ok (cont (iter1, self1, values1, drawn && b))

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::loading]: loop 0:
    Source: 'moulin/unaided/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.Batch.loading_loop
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch E)
  (v : alloc.vec.Vec (Std.Usize × online.AttemptRows))
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (zeros : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (drawn : Bool) :
  Result ((batch.Batch E) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × Bool)
  := do
  loop
    (fun (iter1, self1, values1, drawn1) => batch.Batch.loading_loop.body
      moulin_mpcengineEngineInst v zeros iter1 self1 values1 drawn1)
    (iter, self, values, drawn)

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::loading]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.loading
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (kept : batch.program.Kept) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) moulin_mpc.error.Abort) ×
    (batch.Batch E))
  := do
  let count := alloc.vec.Vec.len kept.attempts
  let i ← online.PACKED
  let i1 ← i * count
  let i2 ← placement.KEY_WITH_MACS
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
  let s1 ← load.opened_share f s kept.loaded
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
  let s5 ← load.signing_share f1 s4
  let (v4, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s5
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
  let s7 ← binding.pad_key_share self.channel s6
  let i4 ← batch.NONCE
  let i5 ← i4 * count
  let v5 ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i5
  let zeros ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
  let (v6, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) zeros
  let (s8, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
  let s9 ← binding.pad_nonces self.channel s8
  let v7 := deref_mut_back3 s9
  let zeros1 := deref_mut_back2 v7
  let v8 := deref_mut_back1 s7
  let s10 := deref_mut_back v8
  let (self1, values2, drawn) ←
    batch.Batch.loading_loop moulin_mpcengineEngineInst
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
    let s12 ← binding.pad_loading self1.channel s11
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

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::load]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.load
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (batch.Batch E))
  := do
  let (o, o1) := core.option.Option.take self.kept
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if self.channel.is_party
    then
      let (r1, self1) ←
        batch.Batch.loading moulin_mpcengineEngineInst { self with kept := o1 }
          val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let data ←
          alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) val1
        let i := alloc.vec.Vec.len val.attempts
        let i1 ← online.PACKED
        let i2 ← i1 * i
        let i3 ← placement.KEY_WITH_MACS
        let i4 ← i3 + i2
        let field1 ← moulin_mpc.wire.Field.values i4
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ field1 ] : Array
            moulin_mpc.wire.Field 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let r2 ← moulin_mpc.channel.Round.with_first ret data
        ok (core.result.Result.Ok r2,
          { self1 with phase := batch.Phase.Load, kept := (some val) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    else
      let i := alloc.vec.Vec.len val.attempts
      let i1 ← online.PACKED
      let i2 ← i1 * i
      let i3 ← placement.KEY_WITH_MACS
      let i4 ← i3 + i2
      let field1 ← moulin_mpc.wire.Field.values i4
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ field1 ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let r1 ←
        moulin_mpc.channel.Round.with_first ret (alloc.vec.Vec.new
          (alloc.vec.Vec Std.U8))
      ok (core.result.Result.Ok r1,
        { self with phase := batch.Phase.Load, kept := (some val) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with kept := o1 })

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::final_check]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.final_check
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (round : Std.Usize) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (batch.Batch E))
  := do
  if round = moulin_mpc.prep.CHECK_ROUNDS
  then batch.Batch.load moulin_mpcengineEngineInst self
  else
    let (r, p, c) ←
      moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst self.prep
        round crs self.channel self.coins landed
    ok (r,
      {
        self
          with
          phase := (batch.Phase.FinalCheck round), coins := c, prep := p
      })

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::run_program]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.run_program
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (batch.Batch E))
  := do
  let (o, o1) := core.option.Option.take self.stages
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, val1, p) ← batch.program.BatchProgram.stage val self.prep.program
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      if val2
      then
        let r2 ←
          moulin_mpc.prep.Prep.opening moulin_mpcengineEngineInst
            { self.prep with program := p } self.channel
        ok (core.result.Result.Ok r2,
          {
            self
              with
              phase := batch.Phase.Program,
              prep := { self.prep with program := p },
              stages := (some val1)
          })
      else
        let k ← batch.program.BatchProgram.keep val1 p
        batch.Batch.final_check moulin_mpcengineEngineInst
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

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::start_program]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.start_program
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (batch.Batch E))
  := do
  let (r, p) ←
    moulin_mpc.prep.Prep.take_products moulin_mpcengineEngineInst self.prep
      self.channel landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, p1) ←
      batch.program.BatchProgram.new p.program self.placement self.params
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      batch.Batch.run_program moulin_mpcengineEngineInst
        { self with prep := { p with program := p1 }, stages := (some val) }
        crs landed
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, { self with prep := { p with program := p1 } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with prep := p })

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::attempts]: loop body 0:
    Source: 'moulin/unaided/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.Batch.attempts_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Option online.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option online.Attempt))) (alloc.vec.Vec (Option online.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done attempts)
  | some _ =>
    let attempts1 ← alloc.vec.Vec.push attempts none
    ok (cont (iter1, attempts1))

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::attempts]: loop 0:
    Source: 'moulin/unaided/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.Batch.attempts_loop0
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Option online.Attempt)) :
  Result (alloc.vec.Vec (Option online.Attempt))
  := do
  loop
    (fun (iter1, attempts1) => batch.Batch.attempts_loop0.body iter1 attempts1)
    (iter, attempts)

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::attempts]: loop body 1:
    Source: 'moulin/unaided/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.Batch.attempts_loop1.body
  (p : moulin_core.params.Params) (sums : Slice moulin_core.field.Fp)
  (rows : alloc.vec.Vec (Std.Usize × online.AttemptRows))
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fq))) (attempts : alloc.vec.Vec (Option online.Attempt)) :
  Result (ControlFlow ((alloc.vec.Vec (Std.Usize × online.AttemptRows)) ×
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq))) × (alloc.vec.Vec (Option online.Attempt)))
    ((alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq))) × (alloc.vec.Vec (Option online.Attempt))))
  := do
  let (o, rows1) ← alloc.vec.Vec.pop Global rows
  match o with
  | none => ok (done (v, attempts))
  | some p1 =>
    let (number, own) := p1
    let i := alloc.vec.Vec.len rows1
    let i1 ← online.PACKED
    let i2 ← i1 * i
    let i3 ← placement.KEY_WITH_MACS
    let «at» ← i3 + i2
    let (o1, v1) ← alloc.vec.Vec.pop Global v
    let y ←
      match o1 with
      | none =>
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          moulin_core.field.Fq)
      | some y1 => ok y1
    let i4 ← online.PACKED
    let i5 ← «at» + i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) sums { start := «at», «end» := i5 }
    let a ← batch.lifting.attempt p own y s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        online.Attempt)) attempts number
    let attempts1 := index_mut_back (some a)
    ok (cont (rows1, v1, attempts1))

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::attempts]: loop 1:
    Source: 'moulin/unaided/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.Batch.attempts_loop1
  (rows : alloc.vec.Vec (Std.Usize × online.AttemptRows))
  (p : moulin_core.params.Params)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fq))) (sums : Slice moulin_core.field.Fp)
  (attempts : alloc.vec.Vec (Option online.Attempt)) :
  Result ((alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq))) × (alloc.vec.Vec (Option online.Attempt)))
  := do
  loop
    (fun (rows1, v1, attempts1) => batch.Batch.attempts_loop1.body p sums rows1
      v1 attempts1)
    (rows, v, attempts)

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::attempts]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.attempts
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E)
  (rows : alloc.vec.Vec (Std.Usize × online.AttemptRows))
  (sums : Slice moulin_core.field.Fp) :
  Result ((alloc.vec.Vec (Option online.Attempt)) × (batch.Batch E))
  := do
  let i ← placement.Placement.attempts self.placement
  let attempts ←
    batch.Batch.attempts_loop0 { start := 0#usize, «end» := i }
      (alloc.vec.Vec.new (Option online.Attempt))
  let (v, attempts1) ←
    batch.Batch.attempts_loop1 rows self.params self.lifted sums attempts
  ok (attempts1, { self with lifted := v })

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::check_key]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.check_key
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (batch.Batch E))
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
    let o2 ← load.key_claims val.loaded s
    let y ←
      lift (Std.Array.to_slice
        (Array.make 1#usize [ (o2, alloc.vec.Vec.new moulin_core.field.Fp) ] :
        Array (moulin_mpc.mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s1 := alloc.vec.Vec.deref sums
    let (attempts, self1) ←
      batch.Batch.attempts moulin_mpcengineEngineInst { self with kept := o1 }
        val.attempts s1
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
      let loaded ← batch.lifting.loaded self1.public.key self1.params s2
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
      ok (core.result.Result.Ok round,
        {
          self1
            with
            phase := batch.Phase.Commit,
            coins := c,
            check := mac_check,
            prepared :=
              (some { channel, loaded, key_share, key_file, attempts })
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

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::ready]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.ready
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (batch.Batch E))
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
      ok (core.result.Result.Ok moulin_mpc.session.Next.Done,
        { self with check := mc, prepared := (some { value with channel := c })
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.session.Next (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with check := mc })

/-- [moulin_unaided::batch::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_unaided::batch::Batch<E>}::coordinator_result]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.coordinator_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) :
  Result ((core.result.Result sign.Prepared moulin_mpc.error.Abort) ×
    (batch.Batch E))
  := do
  let (o, o1) := core.option.Option.take self.prepared
  let r ← moulin_mpc.error.due o
  ok (r, { self with prepared := o1 })

/-- [moulin_unaided::batch::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_unaided::batch::Batch<E>}::party_result]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.party_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) :
  Result ((core.result.Result sign.Prepared moulin_mpc.error.Abort) ×
    (batch.Batch E))
  := do
  let (o, o1) := core.option.Option.take self.prepared
  let r ← moulin_mpc.error.due o
  ok (r, { self with prepared := o1 })

/-- [moulin_unaided::batch::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_unaided::batch::Batch<E>}::hand_out]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.hand_out
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := alloc.vec.Vec.len self.channel.parties.signers
  moulin_mpc.prep.Prep.hand_out moulin_mpcengineEngineInst self.prep i sums

/-- [moulin_unaided::batch::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_unaided::batch::Batch<E>}::step]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.step
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (batch.Batch E))
  := do
  match self.phase with
  | batch.Phase.Nonces =>
    let (r, self1) ← batch.Batch.upload moulin_mpcengineEngineInst self crs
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
  | batch.Phase.Upload =>
    let (r, self1) ← batch.Batch.key moulin_mpcengineEngineInst self landed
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
  | batch.Phase.Key =>
    let (r, self1) ←
      batch.Batch.multiply moulin_mpcengineEngineInst self crs landed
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
  | batch.Phase.Products =>
    let (r, self1) ←
      batch.Batch.start_program moulin_mpcengineEngineInst self crs landed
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
  | batch.Phase.Program =>
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let s := alloc.vec.Vec.deref v
    let p ← moulin_mpc.program.Program.receive self.prep.program s
    let (r, self1) ←
      batch.Batch.run_program moulin_mpcengineEngineInst
        { self with prep := { self.prep with program := p } } crs landed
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
  | batch.Phase.FinalCheck round =>
    let i ← round + 1#usize
    let (r, self1) ←
      batch.Batch.final_check moulin_mpcengineEngineInst self i crs landed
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
  | batch.Phase.Load =>
    let (r, self1) ←
      batch.Batch.check_key moulin_mpcengineEngineInst self landed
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
  | batch.Phase.Commit =>
    let s ← lift (Array.to_slice (Std.Array.empty moulin_mpc.wire.Field))
    let (round, mc) ← moulin_mpc.check.MacCheck.impl.open self.check landed s
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round),
      { self with phase := batch.Phase.Open, check := mc })
  | batch.Phase.Open =>
    batch.Batch.ready moulin_mpcengineEngineInst self landed

/-- [moulin_unaided::batch::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_unaided::batch::Batch<E>}::served]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.served
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) (crs : moulin_mpc.crs.Crs) :
  Result Bool
  := do
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  prepare.expanded crs self.channel l

/-- [moulin_unaided::batch::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_unaided::batch::Batch<E>}::channel]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.channel
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : batch.Batch E) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel →
    batch.Batch E))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- Trait implementation: [moulin_unaided::batch::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::sign::Prepared, moulin_unaided::sign::Prepared> for moulin_unaided::batch::Batch<E>}]
    Source: 'moulin/unaided/src/batch.rs' -/
@[reducible]
def _root_.moulin_unaided.batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared {E : Type}
  (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E) :
  moulin_mpc.session.Session (batch.Batch E) moulin_mpc.crs.Crs sign.Prepared
  sign.Prepared := {
  channel :=
    batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.channel
    moulin_mpcengineEngineInst
  served :=
    batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.served
    moulin_mpcengineEngineInst
  step := batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.step
    moulin_mpcengineEngineInst
  hand_out :=
    batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.hand_out
    moulin_mpcengineEngineInst
  party_result :=
    batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.party_result
    moulin_mpcengineEngineInst
  coordinator_result :=
    batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.coordinator_result
    moulin_mpcengineEngineInst
}

/-- [moulin_unaided::batch::admit]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.admit
  (committee1 : committee.Committee) (key : share.GroupKey)
  (task : moulin_mpc.task.Task) :
  Result (core.result.Result moulin_core.params.Params moulin_mpc.error.Abort)
  := do
  let b ←
    moulin_mpc.task.Kind.Insts.CoreCmpPartialEqKind.eq task.kind
      moulin_mpc.task.Kind.Batch
  let (key1, named) ←
    if b
    then
      do
      let b1 ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
          task.name (some key.name)
      let b2 : Bool ←
        if b1
        then
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            task.committee key.committee
        else ok false
      ok (key, b2)
    else ok (key, false)
  let s := alloc.vec.Vec.deref task.signers
  let b1 ← committee.Committee.is_quorum committee1 s
  let sized : Bool ←
    if b1
    then
      do
      let i ← lift (UScalar.cast .Usize task.attempts)
      moulin_mpc.task.batch_size i
    else ok false
  let b2 : Bool ←
    if named
    then
      if sized
      then
        do
        let a ← committee.Committee.hash committee1
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
          key1.committee a
      else ok false
    else ok false
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := alloc.vec.Vec.len task.signers
    committee.Committee.params committee1 i
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_core.params.Params (core.convert.FromSame moulin_mpc.error.Abort)
      residual

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::coordinator]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.coordinator
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (committee1 : committee.Committee) (key : share.GroupKey)
  (signers : Slice Std.U8) (attempts : Std.U8) :
  Result (core.result.Result ((moulin_mpc.session.Coordinator (batch.Batch E))
    × (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let signers1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 signers
  let r ←
    batch.admit committee1 key
      {
        design := labels.NAME,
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
      moulin_mpc.task.Task.write
        {
          design := labels.NAME,
          kind := moulin_mpc.task.Kind.Batch,
          attempts,
          committee := key.committee,
          signers := signers1,
          «name» := (some key.name),
          resharing := none
        }
    let channel ←
      moulin_mpc.channel.Channel.coordinator
        {
          design := labels.NAME,
          kind := moulin_mpc.task.Kind.Batch,
          attempts,
          committee := key.committee,
          signers := signers1,
          «name» := (some key.name),
          resharing := none
        } 0#usize (some key.crs_seed)
    let i ← committee.Committee.order committee1
    let batch1 ←
      batch.Batch.new moulin_mpcengineEngineInst channel attempts val key i
    let v ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
    let first ← moulin_mpc.channel.Round.silent v
    let c ←
      moulin_mpc.session.Coordinator.begin
        (batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared
        moulin_mpcengineEngineInst) batch1 first
    ok (core.result.Result.Ok (c, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Coordinator (batch.Batch E)) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::start]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.start
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (identity : committee.Identity)
  (share1 : share.Share) (task : Slice Std.U8) (fresh : Array Std.U8 64#usize)
  :
  Result (core.result.Result ((moulin_mpc.session.Party (batch.Batch E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let r ← moulin_mpc.task.Task.admit labels.NAME task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) identity.coins
    let s := alloc.vec.Vec.deref v
    let coins ← moulin_mpc.coins.Coins.new s fresh
    let r1 ← batch.admit share1.committee share1.public val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← moulin_mpc.task.Task.place val share1.index
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ← committee.Committee.place_of share1.committee identity
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i ← val3 + 1#usize
          let i1 ← lift (UScalar.cast .Usize share1.index)
          let r4 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task (i = i1)
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v1 ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
            let v2 ← moulin_mpc.coins.Coins.nonce coins val
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array
                (alloc.vec.Vec Std.U8) 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let first ← moulin_mpc.channel.Round.new v1 ret
            let s1 := alloc.vec.Vec.deref val.signers
            let i2 := alloc.vec.Vec.len val.signers
            let keys ← share.Share.keys_for share1 s1 i2
            let c ←
              moulin_mpc.channel.Channel.party val 0#usize val2 keys (some
                share1.public.crs_seed)
            let i3 ← committee.Committee.order share1.committee
            let batch1 ←
              batch.Batch.new moulin_mpcengineEngineInst c val.attempts val1
                share1.public i3
            let s2 := alloc.vec.Vec.deref batch1.channel.parties.signers
            let l ←
              moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst
                batch1.prep
            let b ←
              moulin_mpc.crs.Crs.holds crs (some share1.public.crs_seed) s2 l
            let r5 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let v3 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
                  share1.mod_p
              let s3 := alloc.vec.Vec.deref v3
              let v4 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fp.Insts.CoreCloneClone s3
              let s4 ←
                moulin_core.secret.Secret.new
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
              let v5 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)
                  share1.mod_q
              let s5 := alloc.vec.Vec.deref v5
              let v6 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fq.Insts.CoreCloneClone s5
              let s6 ←
                moulin_core.secret.Secret.new
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
              moulin_mpc.session.Party.begin
                (batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared
                moulin_mpcengineEngineInst)
                { batch1 with coins, mod_p := s4, mod_q := s6 } first
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((moulin_mpc.session.Party (batch.Batch E)) × (alloc.vec.Vec
                Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((moulin_mpc.session.Party (batch.Batch E)) × (alloc.vec.Vec
              Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((moulin_mpc.session.Party (batch.Batch E)) × (alloc.vec.Vec
            Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((moulin_mpc.session.Party (batch.Batch E)) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party (batch.Batch E)) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Party (batch.Batch E)) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::batch::{moulin_unaided::batch::Batch<E>}::party]:
    Source: 'moulin/unaided/src/batch.rs' -/
def _root_.moulin_unaided.batch.Batch.party
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (identity : committee.Identity)
  (share1 : share.Share) (task : Slice Std.U8) (fresh : Array Std.U8 64#usize)
  :
  Result (core.result.Result ((moulin_mpc.session.Party (batch.Batch E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let started ←
    batch.Batch.start moulin_mpcengineEngineInst crs identity share1 task fresh
  let _ ← secret.erase fresh
  ok started

end moulin_unaided
