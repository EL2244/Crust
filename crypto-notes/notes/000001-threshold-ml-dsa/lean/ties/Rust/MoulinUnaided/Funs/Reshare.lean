-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.Binding
import Rust.MoulinUnaided.Funs.Committee
import Rust.MoulinUnaided.Funs.Convert
import Rust.MoulinUnaided.Funs.Deal
import Rust.MoulinUnaided.Funs.KeygenProgram
import Rust.MoulinUnaided.Funs.Labels
import Rust.MoulinUnaided.Funs.Load
import Rust.MoulinUnaided.Funs.Placement
import Rust.MoulinUnaided.Funs.Prepare
import Rust.MoulinUnaided.Funs.ReshareProgram
import Rust.MoulinUnaided.Funs.Rounds
import Rust.MoulinUnaided.Funs.Secret
import Rust.MoulinUnaided.Funs.Share
import Rust.MoulinUnaided.Funs.ZeroizeSrcLib
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::reshare::ciphertexts]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.ciphertexts
  (landed : moulin_mpc.channel.Landed) : Result (alloc.vec.Vec Std.U8) := do
  let i ← moulin_mpc.channel.Landed.count landed
  let i1 ← i - 2#usize
  let s ← moulin_mpc.channel.Landed.impl.private landed i1
  let got ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i2 ← moulin_mpc.channel.Landed.count landed
  let i3 ← i2 - 1#usize
  let s1 ← moulin_mpc.channel.Landed.impl.private landed i3
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 got s1

/-- [moulin_unaided::reshare::SEED_CHECK]
    Source: 'moulin/unaided/src/reshare.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.reshare.SEED_CHECK : Array moulin_mpc.labels.Echo 2#usize :=
  Array.make 2#usize [
    moulin_mpc.labels.Echo.SeedCommit, moulin_mpc.labels.Echo.SeedOpen
    ]

/-- [moulin_unaided::reshare::SUMS_CHECK]
    Source: 'moulin/unaided/src/reshare.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.reshare.SUMS_CHECK : Array moulin_mpc.labels.Echo 2#usize :=
  Array.make 2#usize [
    moulin_mpc.labels.Echo.ConvertCommit, moulin_mpc.labels.Echo.ConvertOpen
    ]

/-- [moulin_unaided::reshare::test_mod_q]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.test_mod_q
  (sums : Slice moulin_core.field.Fp)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (tested : Slice moulin_core.field.Fp) (landed : moulin_mpc.channel.Landed)
  (threshold : Std.Usize) :
  Result (core.result.Result Unit moulin_mpc.error.Abort)
  := do
  let i ← placement.KEY_WITH_MACS
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp)
      sums { start := i }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) sums { «end» := convert.BASE }
  let dq ← convert.dq s s1
  let s2 := alloc.vec.Vec.deref dq
  let v ←
    moulin_mpc.channel.Landed.listed
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar landed 1#usize
  let s3 := alloc.vec.Vec.deref v
  convert.test tested weights s2 s3 threshold

/-- [moulin_unaided::reshare::task_of]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.task_of
  (old : committee.Committee) (key : share.GroupKey) (signers : Slice Std.U8)
  (new : committee.Committee) :
  Result (core.result.Result moulin_mpc.task.Task moulin_mpc.error.Abort)
  := do
  let a ← committee.Committee.hash old
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 key.committee a
  let b1 ← if b
           then committee.Committee.is_quorum old signers
           else ok false
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len signers
    let r1 ← committee.Committee.key_params old i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 ← committee.Committee.set old
      let i2 ← committee.Committee.set new
      let b2 ← if i1 = i2
               then binding.may_follow old new
               else ok false
      let r2 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let signers1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 signers
        let a1 ← committee.Committee.hash new
        let a2 ← share.key_hash key.key
        ok (core.result.Result.Ok
          {
            design := labels.NAME,
            kind := moulin_mpc.task.Kind.Reshare,
            attempts := 0#u8,
            committee := key.committee,
            signers := signers1,
            «name» := (some key.name),
            resharing := (some (Array.make 2#usize [ a1, a2 ]))
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.task.Task (core.convert.FromSame moulin_mpc.error.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.task.Task (core.convert.FromSame moulin_mpc.error.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_mpc.task.Task (core.convert.FromSame moulin_mpc.error.Abort)
      residual

/-- [moulin_unaided::reshare::admit]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.admit
  (old : committee.Committee) (key : share.GroupKey)
  (new : committee.Committee) (bytes : Slice Std.U8) :
  Result (core.result.Result moulin_mpc.task.Task moulin_mpc.error.Abort)
  := do
  let r ← moulin_mpc.task.Task.admit labels.NAME bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val.signers
    let r1 ← reshare.task_of old key s new
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← moulin_mpc.task.Task.is val1 bytes
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok val1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.task.Task (core.convert.FromSame moulin_mpc.error.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.task.Task (core.convert.FromSame moulin_mpc.error.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_mpc.task.Task (core.convert.FromSame moulin_mpc.error.Abort)
      residual

/-- [moulin_unaided::reshare::{impl core::clone::Clone for moulin_unaided::reshare::Phase}::clone]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Phase.Insts.CoreCloneClone.clone
  (self : reshare.Phase) : Result reshare.Phase := do
  ok self

/-- Trait implementation: [moulin_unaided::reshare::{impl core::clone::Clone for moulin_unaided::reshare::Phase}]
    Source: 'moulin/unaided/src/reshare.rs' -/
@[reducible]
def _root_.moulin_unaided.reshare.Phase.Insts.CoreCloneClone : core.clone.Clone reshare.Phase := {
  clone := reshare.Phase.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_unaided::reshare::{impl core::marker::Copy for moulin_unaided::reshare::Phase}]
    Source: 'moulin/unaided/src/reshare.rs' -/
@[reducible]
def _root_.moulin_unaided.reshare.Phase.Insts.CoreMarkerCopy : core.marker.Copy reshare.Phase := {
  cloneInst := reshare.Phase.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_unaided::reshare::{impl core::marker::StructuralPartialEq for moulin_unaided::reshare::Phase}]
    Source: 'moulin/unaided/src/reshare.rs' -/
@[reducible]
def _root_.moulin_unaided.reshare.Phase.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq reshare.Phase := {
}

/-- [moulin_unaided::reshare::{impl core::cmp::PartialEq<moulin_unaided::reshare::Phase> for moulin_unaided::reshare::Phase}::eq]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Phase.Insts.CoreCmpPartialEqPhase.eq
  (self : reshare.Phase) (other : reshare.Phase) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | reshare.Phase.Nonces => ok true
    | reshare.Phase.Upload => ok true
    | reshare.Phase.Key => ok true
    | reshare.Phase.Products => ok true
    | reshare.Phase.DealTest => ok true
    | reshare.Phase.Program => ok true
    | reshare.Phase.FinalCheck __self_0 =>
      match other with
      | reshare.Phase.Nonces => ok true
      | reshare.Phase.Upload => ok true
      | reshare.Phase.Key => ok true
      | reshare.Phase.Products => ok true
      | reshare.Phase.DealTest => ok true
      | reshare.Phase.Program => ok true
      | reshare.Phase.FinalCheck __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | reshare.Phase.Load => ok true
      | reshare.Phase.Seed => ok true
      | reshare.Phase.SeedCommit => ok true
      | reshare.Phase.SeedOpen => ok true
      | reshare.Phase.Sums => ok true
      | reshare.Phase.SumsCommit => ok true
      | reshare.Phase.SumsOpen => ok true
      | reshare.Phase.Handed => ok true
      | reshare.Phase.Stored => ok true
    | reshare.Phase.Load => ok true
    | reshare.Phase.Seed => ok true
    | reshare.Phase.SeedCommit => ok true
    | reshare.Phase.SeedOpen => ok true
    | reshare.Phase.Sums => ok true
    | reshare.Phase.SumsCommit => ok true
    | reshare.Phase.SumsOpen => ok true
    | reshare.Phase.Handed => ok true
    | reshare.Phase.Stored => ok true
  else ok false

/-- Trait implementation: [moulin_unaided::reshare::{impl core::cmp::PartialEq<moulin_unaided::reshare::Phase> for moulin_unaided::reshare::Phase}]
    Source: 'moulin/unaided/src/reshare.rs' -/
@[reducible]
impl_def reshare.Phase.Insts.CoreCmpPartialEqPhase : core.cmp.PartialEq
  reshare.Phase reshare.Phase := {
  eq := reshare.Phase.Insts.CoreCmpPartialEqPhase.eq
  ne := core.cmp.PartialEq.ne.trait_default
    reshare.Phase.Insts.CoreCmpPartialEqPhase
}

/-- [moulin_unaided::reshare::{impl core::cmp::Eq for moulin_unaided::reshare::Phase}::assert_fields_are_eq]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Phase.Insts.CoreCmpEq.assert_fields_are_eq
  (self : reshare.Phase) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_unaided::reshare::{impl core::cmp::Eq for moulin_unaided::reshare::Phase}]
    Source: 'moulin/unaided/src/reshare.rs' -/
@[reducible]
def _root_.moulin_unaided.reshare.Phase.Insts.CoreCmpEq : core.cmp.Eq reshare.Phase := {
  partialEqInst := reshare.Phase.Insts.CoreCmpPartialEqPhase
  assert_fields_are_eq := reshare.Phase.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::new]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.impl.new
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (channel : moulin_mpc.channel.Channel) (task_hash : Array Std.U8 64#usize)
  (old : committee.Committee) (new : committee.Committee)
  (key : share.GroupKey) :
  Result (reshare.Reshare E)
  := do
  let placement1 ← placement.Placement.reshare
  let c ← committee.Committee.Insts.CoreCloneClone.clone old
  let c1 ← committee.Committee.Insts.CoreCloneClone.clone new
  let gk ← share.GroupKey.Insts.CoreCloneClone.clone key
  let l ← placement.Placement.impl.layout placement1
  let p ← moulin_mpc.prep.Prep.new moulin_mpcengineEngineInst l
  let c2 ← moulin_mpc.coins.Coins.none
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let e ← deal.Encapsulated.none
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let s2 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.I128)
  let t ← moulin_mpc.toss.Tosses.new 4#u8 1#usize
  let mc ← moulin_mpc.check.MacCheck.idle
  ok
    {
      channel,
      phase := reshare.Phase.Nonces,
      task_hash,
      old := c,
      new := c1,
      «public» := gk,
      placement := placement1,
      coins := c2,
      kem_seed := s,
      encapsulated := e,
      mod_p := s1,
      wide := s2,
      prep := p,
      tosses := t,
      fourth := none,
      stages := none,
      kept := none,
      sums := (alloc.vec.Vec.new moulin_core.field.Fp),
      weights := (alloc.vec.Vec.new (Array Std.I16 1280#usize)),
      tested := (alloc.vec.Vec.new moulin_core.field.Fp),
      loaded := none,
      conversion := none,
      claim := none,
      check := mc
    }

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::opening]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.opening
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (round : Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result moulin_mpc.channel.Round
  := do
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let i := alloc.vec.Vec.len self.channel.parties.signers
  let fields ← rounds.reshare_opening moulin_mpcengineEngineInst round l i
  moulin_mpc.channel.Round.with_first fields data

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::upload]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.upload
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (crs : moulin_mpc.crs.Crs) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] :
      Array (alloc.vec.Vec Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  if self.channel.is_party
  then
    let c ← moulin_mpc.coins.Coins.derive self.coins self.channel.sid
    let c1 ← moulin_mpc.coins.Coins.erase c moulin_mpc.coins.Key.Dither
    let r ← deal.Encapsulated.new self.channel self.old self.new c1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, p) ←
        moulin_mpc.prep.Prep.upload moulin_mpcengineEngineInst self.prep crs
          self.channel c1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (ret1, _) ← alloc.vec.Vec.append Global ret val1
        let s := alloc.vec.Vec.deref val.ciphertexts
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let ret2 ← alloc.vec.Vec.push ret1 v
        let r2 ←
          reshare.Reshare.opening moulin_mpcengineEngineInst
            {
              self
                with
                phase := reshare.Phase.Upload,
                coins := c1,
                encapsulated := val,
                prep := p
            } 1#usize ret2
        ok (core.result.Result.Ok r2,
          {
            self
              with
              phase := reshare.Phase.Upload,
              coins := c1,
              encapsulated := val,
              prep := p
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, { self with coins := c1, encapsulated := val, prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, { self with coins := c1 })
  else
    let r ←
      reshare.Reshare.opening moulin_mpcengineEngineInst
        { self with phase := reshare.Phase.Upload } 1#usize ret
    ok (core.result.Result.Ok r, { self with phase := reshare.Phase.Upload })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::dealt]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.dealt
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (stages : reshare.program.ReshareProgram)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) moulin_mpc.error.Abort) ×
    (reshare.Reshare E))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.kem_seed
  let s := alloc.vec.Vec.deref v
  let v1 ← reshare.ciphertexts landed
  let s1 := alloc.vec.Vec.deref v1
  let (r, e, c) ←
    deal.Encapsulated.set_keys self.encapsulated self.channel s self.task_hash
      s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s2 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
    let (dealt, p) ←
      reshare.program.ReshareProgram.dealt stages self.prep.program
    let (sums, p1) ← placement.Placement.sum_masks self.placement p
    let s3 ← lift (Array.to_slice (Array.make 2#usize [ dealt, sums ]))
    let (masks, p2) ← moulin_mpc.program.Program.concat p1 s3
    let masks1 ← moulin_mpc.program.Program.shares_of p2 masks
    let r1 ← deal.wide_integers self.coins
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) masks1
      let s4 := alloc.vec.Vec.deref v2
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I128.Insts.ZeroizeDefaultIsZeroes) val
      let s5 := alloc.vec.Vec.deref v3
      let r2 ←
        deal.deal c self.coins moulin_mpc.parties.Side.New self.new s4 s5
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (v4, _) := val1
        ok (core.result.Result.Ok v4,
          {
            self
              with
              channel := c,
              kem_seed := s2,
              encapsulated := e,
              wide := val,
              prep := { self.prep with program := p2 }
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r3,
          {
            self
              with
              channel := c,
              kem_seed := s2,
              encapsulated := e,
              wide := val,
              prep := { self.prep with program := p2 }
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
          residual
      ok (r2,
        {
          self
            with
            channel := c,
            kem_seed := s2,
            encapsulated := e,
            prep := { self.prep with program := p2 }
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with channel := c, encapsulated := e })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::deal]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.deal
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let (stages, p) ←
    reshare.program.ReshareProgram.new self.prep.program self.placement
  let t ← moulin_mpc.toss.Tosses.keep self.tosses landed 0#usize
  let t1 ← moulin_mpc.toss.Tosses.keep self.prep.tosses landed 1#usize
  if self.channel.is_party
  then
    let (r, self1) ←
      reshare.Reshare.dealt moulin_mpcengineEngineInst
        {
          self
            with
            prep := { self.prep with program := p, tosses := t1 }, tosses := t
        } stages landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, p1) ←
        moulin_mpc.prep.Prep.key moulin_mpcengineEngineInst self1.prep
          self1.channel self1.coins landed 2#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let val2 ← alloc.vec.Vec.push val1 val
        let r2 ←
          reshare.Reshare.opening moulin_mpcengineEngineInst
            {
              self1
                with
                phase := reshare.Phase.Key, prep := p1, stages := (some stages)
            } 2#usize val2
        ok (core.result.Result.Ok r2,
          {
            self1
              with
              phase := reshare.Phase.Key, prep := p1, stages := (some stages)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, { self1 with prep := p1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  else
    let r ←
      reshare.Reshare.opening moulin_mpcengineEngineInst
        {
          self
            with
            phase := reshare.Phase.Key,
            prep := { self.prep with program := p, tosses := t1 },
            tosses := t,
            stages := (some stages)
        } 2#usize (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r,
      {
        self
          with
          phase := reshare.Phase.Key,
          prep := { self.prep with program := p, tosses := t1 },
          tosses := t,
          stages := (some stages)
      })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::multiply]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.multiply
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] :
      Array (alloc.vec.Vec Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  if self.channel.is_party
  then
    let (r, p) ←
      moulin_mpc.prep.Prep.multiply moulin_mpcengineEngineInst self.prep crs
        self.channel self.coins landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (ret1, _) ← alloc.vec.Vec.append Global ret val
      let r1 ←
        reshare.Reshare.opening moulin_mpcengineEngineInst
          { self with phase := reshare.Phase.Products, prep := p } 3#usize ret1
      ok (core.result.Result.Ok r1,
        { self with phase := reshare.Phase.Products, prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, { self with prep := p })
  else
    let r ←
      reshare.Reshare.opening moulin_mpcengineEngineInst
        { self with phase := reshare.Phase.Products } 3#usize ret
    ok (core.result.Result.Ok r, { self with phase := reshare.Phase.Products })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::start_program]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.start_program
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let r ← moulin_mpc.toss.Tosses.open self.tosses self.channel landed 4#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o, o1) := core.option.Option.take self.stages
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, p) ←
        moulin_mpc.prep.Prep.take_products moulin_mpcengineEngineInst 
          self.prep self.channel landed 1#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r3, val2, p1) ←
          reshare.program.ReshareProgram.stage val1 p.program val
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r4 ← keygen.program.dealing_weights val
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let s := alloc.vec.Vec.deref val3
            let c ← binding.bind_vectors self.channel s
            let s1 ←
              moulin_mpc.prep.Prep.pending moulin_mpcengineEngineInst
                { p with program := p1 } c
            let v ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
            let s2 := alloc.vec.Vec.deref v
            let r5 ←
              deal.test_round s2 moulin_mpc.parties.Side.New (alloc.vec.Vec.new
                Std.U8)
            ok (core.result.Result.Ok r5,
              {
                self
                  with
                  channel := c,
                  phase := reshare.Phase.DealTest,
                  prep := { p with program := p1 },
                  fourth := (some val),
                  stages := (some val2)
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                moulin_mpc.channel.Round (core.convert.FromSame
                moulin_mpc.error.Abort) residual
            ok (r5,
              { self with prep := { p with program := p1 }, stages := o1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.channel.Round (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r4, { self with prep := { p with program := p1 }, stages := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r3, { self with prep := p, stages := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, { self with stages := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::loading]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.loading
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (kept : reshare.program.Kept) :
  Result ((alloc.vec.Vec Std.U8) × (reshare.Reshare E))
  := do
  let i ← placement.KEY_WITH_MACS
  let i1 ← convert.WIDE
  let i2 ← i + i1
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i2
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let weight ←
    moulin_mpc.parties.Parties.lagrange
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.channel.parties
      self.channel.place
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mod_p
  let s := alloc.vec.Vec.deref v1
  let s1 ← load.opened_share weight s kept.loaded
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 := alloc.vec.Vec.deref v2
  let values1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values s2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) self.wide
  let s3 := alloc.vec.Vec.deref v3
  let s4 ← convert.masked kept.conversion s3
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v4
  let values2 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values1 s5
  let s6 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let s7 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.I128)
  let (v5, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values2
  let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v5)
  let s9 ← binding.pad_loading self.channel s8
  let v6 := deref_mut_back1 s9
  let values3 := deref_mut_back v6
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values3
  let s10 := alloc.vec.Vec.deref v7
  let v8 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s10
  ok (v8, { self with mod_p := s6, wide := s7 })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::load]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.load
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let (o, o1) := core.option.Option.take self.kept
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (self1, data) ←
      if self.channel.is_party
      then
        do
        let (v, self2) ←
          reshare.Reshare.loading moulin_mpcengineEngineInst
            { self with kept := o1 } val
        let data1 ←
          alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v
        ok (self2, data1)
      else
        ok ({ self with kept := o1 }, alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    let a := Array.repeat 4#usize moulin_core.field.F3.ZERO
    let s ← lift (Array.to_slice a)
    let o2 ← moulin_mpc.mac.Rows.elements val.seed s
    let f ← rounds.loading
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r1 ← moulin_mpc.channel.Round.with_first ret data
    ok (core.result.Result.Ok r1,
      {
        self1
          with
          phase := reshare.Phase.Load,
          loaded := (some val.loaded),
          conversion := (some val.conversion),
          claim := (some o2)
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with kept := o1 })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::final_check]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.final_check
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (round : Std.Usize) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  if round = moulin_mpc.prep.CHECK_ROUNDS
  then reshare.Reshare.load moulin_mpcengineEngineInst self
  else
    let (r, p, c) ←
      moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst self.prep
        round crs self.channel self.coins landed
    ok (r,
      {
        self
          with
          phase := (reshare.Phase.FinalCheck round), coins := c, prep := p
      })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::run_program]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.run_program
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let (o, o1) := core.option.Option.take self.stages
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match self.fourth with
    | none =>
      ok (core.result.Result.Err moulin_mpc.error.Abort.OutOfTurn,
        { self with stages := o1 })
    | some value =>
      let (r1, val1, p) ←
        reshare.program.ReshareProgram.stage val self.prep.program value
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
                phase := reshare.Phase.Program,
                prep := { self.prep with program := p },
                stages := (some val1)
            })
        else
          let k ← reshare.program.ReshareProgram.keep val1 p
          reshare.Reshare.final_check moulin_mpcengineEngineInst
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

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::test_dealt]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.test_dealt
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let i ← committee.Committee.threshold self.new
  let r ← deal.test_degree landed i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let p ← deal.receive_test self.prep.program landed
    reshare.Reshare.run_program moulin_mpcengineEngineInst
      { self with prep := { self.prep with program := p } } crs landed
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::reveal]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.reveal
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (phase : reshare.Phase)
  (fields : alloc.vec.Vec moulin_mpc.wire.Field) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  match self.claim with
  | none => ok (core.result.Result.Err moulin_mpc.error.Abort.OutOfTurn, self)
  | some value =>
    let shares ← moulin_mpc.mac.Opening.shares value
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← moulin_mpc.pads.pad_reveal self.channel s
    let v1 := deref_mut_back1 s1
    let shares1 := deref_mut_back v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares1
    let s2 := alloc.vec.Vec.deref v2
    let v3 ←
      moulin_core.pack.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v3 ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r ← moulin_mpc.channel.Round.with_first fields ret
    ok (core.result.Result.Ok r, { self with phase })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::commit]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.commit
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (phase : reshare.Phase)
  (echoes : Array moulin_mpc.labels.Echo 2#usize)
  (sets : alloc.vec.Vec (moulin_mpc.mac.Opening × (alloc.vec.Vec
  moulin_core.field.Fp))) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let r ← moulin_mpc.check.MacCheck.commit self.channel self.coins echoes sets
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (mac_check, round) := val
    ok (core.result.Result.Ok round, { self with phase, check := mac_check })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::check_seed]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.check_seed
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let seed ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let (o, o1) := core.option.Option.take self.loaded
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref self.sums
    let key ← load.key_claims val s
    let s1 := alloc.vec.Vec.deref seed
    let v ← convert.weights self.channel.sid s1
    let c ← binding.bind_weights self.channel v
    let (o2, o3) := core.option.Option.take self.claim
    let r1 ← moulin_mpc.error.due o2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let y ←
        lift (Std.Array.to_slice
          (Array.make 2#usize [
             (val1, seed), (key, alloc.vec.Vec.new moulin_core.field.Fp)
             ] : Array (moulin_mpc.mac.Opening × (alloc.vec.Vec
          moulin_core.field.Fp)) 2#usize))
      let ret := alloc.slice.Slice.into_vec y
      reshare.Reshare.commit moulin_mpcengineEngineInst
        { self with channel := c, weights := v, loaded := o1, claim := o3 }
        reshare.Phase.SeedCommit reshare.SEED_CHECK ret
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2,
        { self with channel := c, weights := v, loaded := o1, claim := o3 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with loaded := o1 })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::reveal_sums]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.reveal_sums
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let (r, mc) ← moulin_mpc.check.MacCheck.settle self.check self.channel landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, o1) := core.option.Option.take self.conversion
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← placement.KEY_WITH_MACS
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          moulin_core.field.Fp) self.sums { start := i }
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          moulin_core.field.Fp) self.sums { «end» := convert.BASE }
      let o2 ← convert.claims val self.weights s s1
      let v ← rounds.conversion_sums
      reshare.Reshare.reveal moulin_mpcengineEngineInst
        { self with conversion := o1, claim := (some o2), check := mc }
        reshare.Phase.Sums v
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, { self with conversion := o1, check := mc })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with check := mc })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::check_sums]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.check_sums
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.Reshare E))
  := do
  let v ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let (o, o1) := core.option.Option.take self.claim
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref v
    let v1 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (val, v1) ] : Array
        (moulin_mpc.mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (round, self1) ←
      reshare.Reshare.commit moulin_mpcengineEngineInst
        { self with tested := v, claim := o1 } reshare.Phase.SumsCommit
        reshare.SUMS_CHECK ret
    let c ← moulin_mpc.coins.Coins.erase self1.coins moulin_mpc.coins.Key.Check
    ok (round, { self1 with coins := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let round ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (round, { self with tested := v, claim := o1 })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::hand_over]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.hand_over
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (reshare.Reshare E))
  := do
  let (r, mc) ← moulin_mpc.check.MacCheck.settle self.check self.channel landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.sums
    let s1 := alloc.vec.Vec.deref self.tested
    let i ← committee.Committee.threshold self.new
    let r1 ← reshare.test_mod_q s self.weights s1 landed i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let f ← rounds.handed
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let s2 ← lift (Array.to_slice self.prep.next_seed)
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      let y1 ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret1 := alloc.slice.Slice.into_vec y1
      let round ← moulin_mpc.channel.Round.new ret ret1
      if self.channel.is_party
      then
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Last round),
          { self with phase := reshare.Phase.Handed, check := mc })
      else
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round),
          { self with phase := reshare.Phase.Handed, check := mc })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, { self with check := mc })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.session.Next (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with check := mc })

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::name]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.name
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) :
  Result (moulin_mpc.channel.Round × (reshare.Reshare E))
  := do
  let a ← committee.Committee.hash self.new
  let v ← rounds.stored moulin_mpc.parties.Side.New
  let r ← moulin_mpc.channel.Round.silent v
  ok (r,
    {
      self
        with
        phase := reshare.Phase.Stored,
        «public» :=
          {
            self.public
              with
              committee := a,
              «name» := self.channel.digest,
              crs_seed := self.prep.next_seed
          }
    })

/-- [moulin_unaided::reshare::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, (), moulin_unaided::share::GroupKey> for moulin_unaided::reshare::Reshare<E>}::coordinator_result]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.coordinator_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) :
  Result ((core.result.Result share.GroupKey moulin_mpc.error.Abort) ×
    (reshare.Reshare E))
  := do
  let gk ← share.GroupKey.Insts.CoreCloneClone.clone self.public
  ok (core.result.Result.Ok gk, self)

/-- [moulin_unaided::reshare::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, (), moulin_unaided::share::GroupKey> for moulin_unaided::reshare::Reshare<E>}::party_result]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.party_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (reshare.Reshare
    E))
  := do
  ok (core.result.Result.Err moulin_mpc.error.Abort.OutOfTurn, self)

/-- [moulin_unaided::reshare::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, (), moulin_unaided::share::GroupKey> for moulin_unaided::reshare::Reshare<E>}::hand_out]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.hand_out
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := alloc.vec.Vec.len self.channel.parties.signers
  moulin_mpc.prep.Prep.hand_out moulin_mpcengineEngineInst self.prep i sums

/-- [moulin_unaided::reshare::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, (), moulin_unaided::share::GroupKey> for moulin_unaided::reshare::Reshare<E>}::step]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.step
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (reshare.Reshare E))
  := do
  match self.phase with
  | reshare.Phase.Nonces =>
    let (r, self1) ← reshare.Reshare.upload moulin_mpcengineEngineInst self crs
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
  | reshare.Phase.Upload =>
    let (r, self1) ←
      reshare.Reshare.deal moulin_mpcengineEngineInst self landed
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
  | reshare.Phase.Key =>
    let (r, self1) ←
      reshare.Reshare.multiply moulin_mpcengineEngineInst self crs landed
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
  | reshare.Phase.Products =>
    let (r, self1) ←
      reshare.Reshare.start_program moulin_mpcengineEngineInst self landed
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
  | reshare.Phase.DealTest =>
    let (r, self1) ←
      reshare.Reshare.test_dealt moulin_mpcengineEngineInst self crs landed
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
  | reshare.Phase.Program =>
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let s := alloc.vec.Vec.deref v
    let p ← moulin_mpc.program.Program.receive self.prep.program s
    let (r, self1) ←
      reshare.Reshare.run_program moulin_mpcengineEngineInst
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
  | reshare.Phase.FinalCheck round =>
    let i ← round + 1#usize
    let (r, self1) ←
      reshare.Reshare.final_check moulin_mpcengineEngineInst self i crs landed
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
  | reshare.Phase.Load =>
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let f ← rounds.seed
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (r, self1) ←
      reshare.Reshare.reveal moulin_mpcengineEngineInst { self with sums := v }
        reshare.Phase.Seed ret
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
  | reshare.Phase.Seed =>
    let (r, self1) ←
      reshare.Reshare.check_seed moulin_mpcengineEngineInst self landed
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
  | reshare.Phase.SeedCommit =>
    let s ← lift (Array.to_slice (Std.Array.empty moulin_mpc.wire.Field))
    let (round, mc) ← moulin_mpc.check.MacCheck.impl.open self.check landed s
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round),
      { self with phase := reshare.Phase.SeedOpen, check := mc })
  | reshare.Phase.SeedOpen =>
    let (r, self1) ←
      reshare.Reshare.reveal_sums moulin_mpcengineEngineInst self landed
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
  | reshare.Phase.Sums =>
    let (r, self1) ←
      reshare.Reshare.check_sums moulin_mpcengineEngineInst self landed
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
  | reshare.Phase.SumsCommit =>
    let f ← rounds.listed_mod_q moulin_mpc.parties.Side.New
    let s ← lift (Array.to_slice (Array.make 1#usize [ f ]))
    let (round, mc) ← moulin_mpc.check.MacCheck.impl.open self.check landed s
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round),
      { self with phase := reshare.Phase.SumsOpen, check := mc })
  | reshare.Phase.SumsOpen =>
    reshare.Reshare.hand_over moulin_mpcengineEngineInst self landed
  | reshare.Phase.Handed =>
    let (round, self1) ← reshare.Reshare.name moulin_mpcengineEngineInst self
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
  | reshare.Phase.Stored =>
    ok (core.result.Result.Ok moulin_mpc.session.Next.Done, self)

/-- [moulin_unaided::reshare::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, (), moulin_unaided::share::GroupKey> for moulin_unaided::reshare::Reshare<E>}::served]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.served
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) (crs : moulin_mpc.crs.Crs) :
  Result Bool
  := do
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  prepare.expanded crs self.channel l

/-- [moulin_unaided::reshare::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, (), moulin_unaided::share::GroupKey> for moulin_unaided::reshare::Reshare<E>}::channel]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.channel
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.Reshare E) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel →
    reshare.Reshare E))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- Trait implementation: [moulin_unaided::reshare::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, (), moulin_unaided::share::GroupKey> for moulin_unaided::reshare::Reshare<E>}]
    Source: 'moulin/unaided/src/reshare.rs' -/
@[reducible]
def _root_.moulin_unaided.reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey {E : Type}
  (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E) :
  moulin_mpc.session.Session (reshare.Reshare E) moulin_mpc.crs.Crs Unit
  share.GroupKey := {
  channel :=
    reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.channel
    moulin_mpcengineEngineInst
  served :=
    reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.served
    moulin_mpcengineEngineInst
  step := reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.step
    moulin_mpcengineEngineInst
  hand_out :=
    reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.hand_out
    moulin_mpcengineEngineInst
  party_result :=
    reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.party_result
    moulin_mpcengineEngineInst
  coordinator_result :=
    reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey.coordinator_result
    moulin_mpcengineEngineInst
}

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::coordinator]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.coordinator
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (old : committee.Committee) (key : share.GroupKey) (signers : Slice Std.U8)
  (new : committee.Committee) :
  Result (core.result.Result ((moulin_mpc.session.Coordinator (reshare.Reshare
    E)) × (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let r ← reshare.task_of old key signers new
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let bytes ← moulin_mpc.task.Task.write val
    let hash ← moulin_mpc.task.Task.hash val
    let i ← committee.Committee.size new
    let c ← moulin_mpc.channel.Channel.coordinator val i (some key.crs_seed)
    let reshare1 ←
      reshare.Reshare.impl.new moulin_mpcengineEngineInst c hash old new key
    let v ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.All
    let first ← moulin_mpc.channel.Round.silent v
    let c1 ←
      moulin_mpc.session.Coordinator.begin
        (reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey
        moulin_mpcengineEngineInst) reshare1 first
    ok (core.result.Result.Ok (c1, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Coordinator (reshare.Reshare E)) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::start]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.start
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (identity : committee.Identity)
  (share1 : share.Share) (new : committee.Committee) (task : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (reshare.Reshare E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) identity.coins
  let s := alloc.vec.Vec.deref v
  let coins ← moulin_mpc.coins.Coins.new s fresh
  let r ← reshare.admit share1.committee share1.public new task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← committee.Committee.place_of share1.committee identity
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← val1 + 1#usize
      let i1 ← lift (UScalar.cast .Usize share1.index)
      let r2 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task (i = i1)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ← moulin_mpc.task.Task.place val share1.index
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let hash ← moulin_mpc.task.Task.hash val
          let s1 := alloc.vec.Vec.deref val.signers
          let i2 := alloc.vec.Vec.len val.signers
          let i3 ← committee.Committee.size new
          let i4 ← i2 + i3
          let keys ← share.Share.keys_for share1 s1 i4
          let v1 ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.All
          let v2 ← moulin_mpc.coins.Coins.nonce coins val
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array
              (alloc.vec.Vec Std.U8) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let first ← moulin_mpc.channel.Round.new v1 ret
          let i5 ← committee.Committee.size new
          let channel ←
            moulin_mpc.channel.Channel.party val i5 val2 keys (some
              share1.public.crs_seed)
          let reshare1 ←
            reshare.Reshare.impl.new moulin_mpcengineEngineInst channel hash
              share1.committee new share1.public
          let s2 := alloc.vec.Vec.deref reshare1.channel.parties.signers
          let l ←
            moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst
              reshare1.prep
          let b ←
            moulin_mpc.crs.Crs.holds crs (some share1.public.crs_seed) s2 l
          let r4 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v3 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) identity.kem
            let s3 := alloc.vec.Vec.deref v3
            let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
            let s4 ←
              moulin_core.secret.Secret.new
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) v4
            let v5 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share1.mod_p
            let s5 := alloc.vec.Vec.deref v5
            let v6 ←
              alloc.slice.Slice.to_vec
                moulin_core.field.Fp.Insts.CoreCloneClone s5
            let s6 ←
              moulin_core.secret.Secret.new
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v6
            moulin_mpc.session.Party.begin
              (reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey
              moulin_mpcengineEngineInst)
              { reshare1 with coins, kem_seed := s4, mod_p := s6 } first
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((moulin_mpc.session.Party (reshare.Reshare E)) × (alloc.vec.Vec
              Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((moulin_mpc.session.Party (reshare.Reshare E)) × (alloc.vec.Vec
            Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((moulin_mpc.session.Party (reshare.Reshare E)) × (alloc.vec.Vec
          Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party (reshare.Reshare E)) × (alloc.vec.Vec
        Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Party (reshare.Reshare E)) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::reshare::{moulin_unaided::reshare::Reshare<E>}::party]:
    Source: 'moulin/unaided/src/reshare.rs' -/
def _root_.moulin_unaided.reshare.Reshare.party
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (identity : committee.Identity)
  (share1 : share.Share) (new : committee.Committee) (consent : share.Consent)
  (task : Slice Std.U8) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (reshare.Reshare E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let v ← share.Share.key_file share1
  let s := alloc.vec.Vec.deref v
  let a ← committee.Committee.hash new
  let r ← share.Consent.names consent s share1.index a
  let started ←
    match r with
    | core.result.Result.Ok _ =>
      reshare.Reshare.start moulin_mpcengineEngineInst crs identity share1 new
        task fresh
    | core.result.Result.Err abort => ok (core.result.Result.Err abort)
  let _ ← secret.erase fresh
  ok started

end moulin_unaided
