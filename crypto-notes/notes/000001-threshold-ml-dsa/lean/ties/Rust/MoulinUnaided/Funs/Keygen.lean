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
import Rust.MoulinUnaided.Funs.Placement
import Rust.MoulinUnaided.Funs.Prepare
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

/-- [moulin_unaided::keygen::{impl core::clone::Clone for moulin_unaided::keygen::Phase}::clone]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Phase.Insts.CoreCloneClone.clone
  (self : keygen.Phase) : Result keygen.Phase := do
  ok self

/-- Trait implementation: [moulin_unaided::keygen::{impl core::clone::Clone for moulin_unaided::keygen::Phase}]
    Source: 'moulin/unaided/src/keygen.rs' -/
@[reducible]
def _root_.moulin_unaided.keygen.Phase.Insts.CoreCloneClone : core.clone.Clone keygen.Phase := {
  clone := keygen.Phase.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_unaided::keygen::{impl core::marker::Copy for moulin_unaided::keygen::Phase}]
    Source: 'moulin/unaided/src/keygen.rs' -/
@[reducible]
def _root_.moulin_unaided.keygen.Phase.Insts.CoreMarkerCopy : core.marker.Copy keygen.Phase := {
  cloneInst := keygen.Phase.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_unaided::keygen::{impl core::marker::StructuralPartialEq for moulin_unaided::keygen::Phase}]
    Source: 'moulin/unaided/src/keygen.rs' -/
@[reducible]
def _root_.moulin_unaided.keygen.Phase.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.Phase := {
}

/-- [moulin_unaided::keygen::{impl core::cmp::PartialEq<moulin_unaided::keygen::Phase> for moulin_unaided::keygen::Phase}::eq]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Phase.Insts.CoreCmpPartialEqPhase.eq
  (self : keygen.Phase) (other : keygen.Phase) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | keygen.Phase.Nonces => ok true
    | keygen.Phase.Upload => ok true
    | keygen.Phase.Key => ok true
    | keygen.Phase.Products => ok true
    | keygen.Phase.DealTest => ok true
    | keygen.Phase.Program => ok true
    | keygen.Phase.FinalCheck __self_0 =>
      match other with
      | keygen.Phase.Nonces => ok true
      | keygen.Phase.Upload => ok true
      | keygen.Phase.Key => ok true
      | keygen.Phase.Products => ok true
      | keygen.Phase.DealTest => ok true
      | keygen.Phase.Program => ok true
      | keygen.Phase.FinalCheck __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | keygen.Phase.Convert => ok true
      | keygen.Phase.Seed => ok true
      | keygen.Phase.SeedCommit => ok true
      | keygen.Phase.SeedOpen => ok true
      | keygen.Phase.Claims => ok true
      | keygen.Phase.ClaimsCommit => ok true
      | keygen.Phase.ClaimsOpen => ok true
      | keygen.Phase.Stored => ok true
    | keygen.Phase.Convert => ok true
    | keygen.Phase.Seed => ok true
    | keygen.Phase.SeedCommit => ok true
    | keygen.Phase.SeedOpen => ok true
    | keygen.Phase.Claims => ok true
    | keygen.Phase.ClaimsCommit => ok true
    | keygen.Phase.ClaimsOpen => ok true
    | keygen.Phase.Stored => ok true
  else ok false

/-- Trait implementation: [moulin_unaided::keygen::{impl core::cmp::PartialEq<moulin_unaided::keygen::Phase> for moulin_unaided::keygen::Phase}]
    Source: 'moulin/unaided/src/keygen.rs' -/
@[reducible]
impl_def keygen.Phase.Insts.CoreCmpPartialEqPhase : core.cmp.PartialEq
  keygen.Phase keygen.Phase := {
  eq := keygen.Phase.Insts.CoreCmpPartialEqPhase.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.Phase.Insts.CoreCmpPartialEqPhase
}

/-- [moulin_unaided::keygen::{impl core::cmp::Eq for moulin_unaided::keygen::Phase}::assert_fields_are_eq]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Phase.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.Phase) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_unaided::keygen::{impl core::cmp::Eq for moulin_unaided::keygen::Phase}]
    Source: 'moulin/unaided/src/keygen.rs' -/
@[reducible]
def _root_.moulin_unaided.keygen.Phase.Insts.CoreCmpEq : core.cmp.Eq keygen.Phase := {
  partialEqInst := keygen.Phase.Insts.CoreCmpPartialEqPhase
  assert_fields_are_eq := keygen.Phase.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::new]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.new
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (channel : moulin_mpc.channel.Channel) (committee1 : committee.Committee)
  (coins : moulin_mpc.coins.Coins) :
  Result (core.result.Result (keygen.Keygen E) moulin_mpc.error.Abort)
  := do
  let i ← committee.Committee.threshold committee1
  let r ← committee.Committee.key_params committee1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let placement1 ← placement.Placement.keygen val.key
    let c ← committee.Committee.Insts.CoreCloneClone.clone committee1
    let l ← placement.Placement.impl.layout placement1
    let p ← moulin_mpc.prep.Prep.new moulin_mpcengineEngineInst l
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
    let e ← deal.Encapsulated.none
    let p1 ← deal.Points.zero
    let s1 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.I128)
    let mc ← moulin_mpc.check.MacCheck.idle
    ok (core.result.Result.Ok
      {
        channel,
        phase := keygen.Phase.Nonces,
        committee := c,
        placement := placement1,
        params := val,
        coins,
        kem_seed := s,
        encapsulated := e,
        points := p1,
        wide := s1,
        prep := p,
        stages := none,
        fourth := none,
        kept := none,
        delta := (alloc.vec.Vec.new moulin_core.field.Fp),
        sums := (alloc.vec.Vec.new moulin_core.field.Fp),
        weights := (alloc.vec.Vec.new (Array Std.I16 1280#usize)),
        matrix := none,
        after_seed := none,
        claims := (alloc.vec.Vec.new moulin_mpc.mac.Opening),
        check := mc,
        revealed := (alloc.vec.Vec.new moulin_core.field.Fp),
        listed := (alloc.vec.Vec.new moulin_core.field.Fq),
        «public» := none,
        share := none
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Keygen E) (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::opening]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.opening
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (round : Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result moulin_mpc.channel.Round
  := do
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let i ← committee.Committee.size self.committee
  let v ← rounds.keygen_opening moulin_mpcengineEngineInst round l i
  moulin_mpc.channel.Round.with_first v data

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::upload]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.upload
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (crs : moulin_mpc.crs.Crs) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  if self.channel.is_party
  then
    let c ← moulin_mpc.coins.Coins.derive self.coins self.channel.sid
    let c1 ← moulin_mpc.coins.Coins.erase c moulin_mpc.coins.Key.Dither
    let r ← deal.Encapsulated.new self.channel self.committee self.committee c1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, p) ←
        moulin_mpc.prep.Prep.upload moulin_mpcengineEngineInst self.prep crs
          self.channel c1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s := alloc.vec.Vec.deref val.ciphertexts
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let val2 ← alloc.vec.Vec.push val1 v
        let r2 ←
          keygen.Keygen.opening moulin_mpcengineEngineInst
            {
              self
                with
                phase := keygen.Phase.Upload,
                coins := c1,
                encapsulated := val,
                prep := p
            } 1#usize val2
        ok (core.result.Result.Ok r2,
          {
            self
              with
              phase := keygen.Phase.Upload,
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
      keygen.Keygen.opening moulin_mpcengineEngineInst
        { self with phase := keygen.Phase.Upload } 1#usize (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r, { self with phase := keygen.Phase.Upload })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::dealt]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.dealt
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) moulin_mpc.error.Abort) ×
    (keygen.Keygen E))
  := do
  let context ← committee.Committee.hash self.committee
  let i ← moulin_mpc.channel.Landed.count landed
  let i1 ← i - 1#usize
  let got ← moulin_mpc.channel.Landed.impl.private landed i1
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.kem_seed
  let s := alloc.vec.Vec.deref v
  let (r, e, c) ←
    deal.Encapsulated.set_keys self.encapsulated self.channel s context got
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
    let (dealt, p) ←
      placement.Placement.dealt_masks self.placement self.prep.program
    let (sums, p1) ← placement.Placement.sum_masks self.placement p
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ dealt, sums ]))
    let (masks, p2) ← moulin_mpc.program.Program.concat p1 s2
    let masks1 ← moulin_mpc.program.Program.shares_of p2 masks
    let r1 ← deal.wide_integers self.coins
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) masks1
      let s3 := alloc.vec.Vec.deref v1
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I128.Insts.ZeroizeDefaultIsZeroes) val
      let s4 := alloc.vec.Vec.deref v2
      let r2 ←
        deal.deal c self.coins moulin_mpc.parties.Side.Signers self.committee
          s3 s4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (sent, own) := val1
        ok (core.result.Result.Ok sent,
          {
            self
              with
              channel := c,
              kem_seed := s1,
              encapsulated := e,
              points := own,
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
              kem_seed := s1,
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
            kem_seed := s1,
            encapsulated := e,
            prep := { self.prep with program := p2 }
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with channel := c, encapsulated := e })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::deal]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.deal
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  let t ← moulin_mpc.toss.Tosses.keep self.prep.tosses landed 0#usize
  if self.channel.is_party
  then
    let (r, self1) ←
      keygen.Keygen.dealt moulin_mpcengineEngineInst
        { self with prep := { self.prep with tosses := t } } landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, p) ←
        moulin_mpc.prep.Prep.key moulin_mpcengineEngineInst self1.prep
          self1.channel self1.coins landed 1#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let val2 ← alloc.vec.Vec.push val1 val
        let r2 ←
          keygen.Keygen.opening moulin_mpcengineEngineInst
            { self1 with phase := keygen.Phase.Key, prep := p } 2#usize val2
        ok (core.result.Result.Ok r2,
          { self1 with phase := keygen.Phase.Key, prep := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, { self1 with prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  else
    let r ←
      keygen.Keygen.opening moulin_mpcengineEngineInst
        {
          self
            with
            phase := keygen.Phase.Key, prep := { self.prep with tosses := t }
        } 2#usize (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r,
      {
        self
          with
          phase := keygen.Phase.Key, prep := { self.prep with tosses := t }
      })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::multiply]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.multiply
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  if self.channel.is_party
  then
    let (r, p) ←
      moulin_mpc.prep.Prep.multiply moulin_mpcengineEngineInst self.prep crs
        self.channel self.coins landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← moulin_mpc.channel.Landed.count landed
      let i1 ← i - 1#usize
      let (r1, p1) ← deal.Points.add_dealt self.points self.channel landed i1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ← moulin_mpc.toss.Tosses.opening p.tosses 4#u8
        let data ←
          alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v
        let (data1, _) ← alloc.vec.Vec.append Global data val
        let r2 ←
          keygen.Keygen.opening moulin_mpcengineEngineInst
            { self with phase := keygen.Phase.Products, points := p1, prep := p
            } 3#usize data1
        ok (core.result.Result.Ok r2,
          { self with phase := keygen.Phase.Products, points := p1, prep := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, { self with points := p1, prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, { self with prep := p })
  else
    let r ←
      keygen.Keygen.opening moulin_mpcengineEngineInst
        { self with phase := keygen.Phase.Products } 3#usize (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r, { self with phase := keygen.Phase.Products })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::start_program]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.start_program
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  let r ← moulin_mpc.toss.Tosses.open self.prep.tosses self.channel landed 4#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, p) ←
      moulin_mpc.prep.Prep.take_products moulin_mpcengineEngineInst self.prep
        self.channel landed 1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, p1) ←
        keygen.program.KeygenProgram.new p.program self.placement self.params
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r3, val2, p2) ← keygen.program.KeygenProgram.stage val1 p1 val
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r4 ← keygen.program.dealing_weights val
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let s := alloc.vec.Vec.deref val3
            let c ← binding.bind_vectors self.channel s
            if c.is_party
            then
              let r5 ← deal.Points.test_values self.points val
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let s1 ←
                  moulin_mpc.prep.Prep.pending moulin_mpcengineEngineInst
                    { p with program := p2 } c
                let v ←
                  moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
                let s2 := alloc.vec.Vec.deref v
                let r6 ←
                  deal.test_round s2 moulin_mpc.parties.Side.Signers val4
                ok (core.result.Result.Ok r6,
                  {
                    self
                      with
                      channel := c,
                      phase := keygen.Phase.DealTest,
                      prep := { p with program := p2 },
                      stages := (some val2),
                      fourth := (some val)
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    moulin_mpc.channel.Round (core.convert.FromSame
                    moulin_mpc.error.Abort) residual
                ok (r6,
                  { self with channel := c, prep := { p with program := p2 } })
            else
              let s1 ←
                moulin_mpc.prep.Prep.pending moulin_mpcengineEngineInst
                  { p with program := p2 } c
              let v ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
              let s2 := alloc.vec.Vec.deref v
              let r5 ←
                deal.test_round s2 moulin_mpc.parties.Side.Signers
                  (alloc.vec.Vec.new Std.U8)
              ok (core.result.Result.Ok r5,
                {
                  self
                    with
                    channel := c,
                    phase := keygen.Phase.DealTest,
                    prep := { p with program := p2 },
                    stages := (some val2),
                    fourth := (some val)
                })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                moulin_mpc.channel.Round (core.convert.FromSame
                moulin_mpc.error.Abort) residual
            ok (r5, { self with prep := { p with program := p2 } })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.channel.Round (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r4, { self with prep := { p with program := p2 } })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r3, { self with prep := { p with program := p1 } })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, { self with prep := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::convert]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.convert
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  if self.channel.is_party
  then
    match self.kept with
    | none =>
      ok (core.result.Result.Err moulin_mpc.error.Abort.OutOfTurn, self)
    | some value =>
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I128.Insts.ZeroizeDefaultIsZeroes) self.wide
      let s := alloc.vec.Vec.deref v
      let values ← keygen.program.Kept.masked value s
      let s1 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I128.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.I128)
      let (v1, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s3 ← binding.pad_conversion self.channel s2
      let v2 := deref_mut_back1 s3
      let values1 := deref_mut_back v2
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
      let s4 := alloc.vec.Vec.deref v3
      let v4 ←
        moulin_core.pack.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s4
      let data ←
        alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v4
      let i ← convert.WIDE
      let f ← moulin_mpc.rounds.opened_to_all i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let r ← moulin_mpc.channel.Round.with_first ret data
      ok (core.result.Result.Ok r,
        { self with phase := keygen.Phase.Convert, wide := s1 })
  else
    let i ← convert.WIDE
    let f ← moulin_mpc.rounds.opened_to_all i
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r ←
      moulin_mpc.channel.Round.with_first ret (alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8))
    ok (core.result.Result.Ok r, { self with phase := keygen.Phase.Convert })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::final_check]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.final_check
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (round : Std.Usize) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  if round = moulin_mpc.prep.CHECK_ROUNDS
  then keygen.Keygen.convert moulin_mpcengineEngineInst self
  else
    let (r, p, c) ←
      moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst self.prep
        round crs self.channel self.coins landed
    ok (r,
      {
        self
          with
          phase := (keygen.Phase.FinalCheck round), coins := c, prep := p
      })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::run_program]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.run_program
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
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
        keygen.program.KeygenProgram.stage val self.prep.program value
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
                phase := keygen.Phase.Program,
                prep := { self.prep with program := p },
                stages := (some val1)
            })
        else
          let k ← keygen.program.KeygenProgram.keep val1 p
          keygen.Keygen.final_check moulin_mpcengineEngineInst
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

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::test_dealt]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.test_dealt
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  let i ← committee.Committee.threshold self.committee
  let r ← deal.test_degree landed i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let p ← deal.receive_test self.prep.program landed
    keygen.Keygen.run_program moulin_mpcengineEngineInst
      { self with prep := { self.prep with program := p } } crs landed
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::reveal]: loop body 0:
    Source: 'moulin/unaided/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.Keygen.reveal_loop.body
  (claims : alloc.vec.Vec moulin_mpc.mac.Opening)
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Opening) claims i
    let s ← moulin_mpc.mac.Opening.shares o1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let shares1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares s1
    ok (cont (iter1, shares1))

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::reveal]: loop 0:
    Source: 'moulin/unaided/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.Keygen.reveal_loop
  (iter : core.ops.range.Range Std.Usize)
  (claims : alloc.vec.Vec moulin_mpc.mac.Opening)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => keygen.Keygen.reveal_loop.body claims iter1
      shares1)
    (iter, shares)

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::reveal]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.reveal
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (claims : alloc.vec.Vec moulin_mpc.mac.Opening) :
  Result (moulin_mpc.channel.Round × (keygen.Keygen E))
  := do
  let shares ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let i := alloc.vec.Vec.len claims
  let shares1 ←
    keygen.Keygen.reveal_loop { start := 0#usize, «end» := i } claims shares
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← moulin_mpc.pads.pad_reveal self.channel s
  let v1 := deref_mut_back1 s1
  let shares2 := deref_mut_back v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares2
  let i1 := alloc.vec.Vec.len v2
  let f ← moulin_mpc.rounds.opened_to_all i1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
      moulin_mpc.wire.Field 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares2
  let s2 := alloc.vec.Vec.deref v3
  let v4 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v4 ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let r ← moulin_mpc.channel.Round.new ret ret1
  ok (r, { self with claims })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::commit]: loop body 0:
    Source: 'moulin/unaided/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.Keygen.commit_loop.body
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (v1 : alloc.vec.Vec moulin_mpc.mac.Opening)
  (sets : alloc.vec.Vec (moulin_mpc.mac.Opening × (alloc.vec.Vec
  moulin_core.field.Fp))) («end» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec moulin_mpc.mac.Opening) × (alloc.vec.Vec
    (moulin_mpc.mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))) ×
    Std.Usize) ((alloc.vec.Vec moulin_mpc.mac.Opening) × (alloc.vec.Vec
    (moulin_mpc.mac.Opening × (alloc.vec.Vec moulin_core.field.Fp)))))
  := do
  let (o, v2) ← alloc.vec.Vec.pop Global v1
  match o with
  | none => ok (done (v2, sets))
  | some claim =>
    let i ← moulin_mpc.mac.Opening.impl.rows claim
    let i1 ← moulin_mpc.mac.KEYS * i
    let start ← «end» - i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start, «end» }
    let v3 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
    let sets1 ← alloc.vec.Vec.push sets (claim, v3)
    ok (cont (v2, sets1, start))

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::commit]: loop 0:
    Source: 'moulin/unaided/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.Keygen.commit_loop
  (v : alloc.vec.Vec moulin_mpc.mac.Opening)
  (v1 : alloc.vec.Vec moulin_core.field.Fp)
  (sets : alloc.vec.Vec (moulin_mpc.mac.Opening × (alloc.vec.Vec
  moulin_core.field.Fp))) («end» : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.mac.Opening) × (alloc.vec.Vec
    (moulin_mpc.mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  loop
    (fun (v2, sets1, end1) => keygen.Keygen.commit_loop.body v1 v2 sets1 end1)
    (v, sets, «end»)

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::commit]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.commit
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (echoes : Array moulin_mpc.labels.Echo 2#usize) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  let «end» := alloc.vec.Vec.len self.revealed
  let (v, sets) ←
    keygen.Keygen.commit_loop self.claims self.revealed (alloc.vec.Vec.new
      (moulin_mpc.mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))) «end»
  let r ← moulin_mpc.check.MacCheck.commit self.channel self.coins echoes sets
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (mac_check, round) := val
    ok (core.result.Result.Ok round,
      { self with claims := v, check := mac_check })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with claims := v })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::reveal_seed]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.reveal_seed
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  let (o, o1) := core.option.Option.take self.kept
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (seed, after_seed, delta) ← keygen.program.Kept.impl.seed val
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ seed ] : Array
        moulin_mpc.mac.Opening 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (r1, self1) ←
      keygen.Keygen.reveal moulin_mpcengineEngineInst
        {
          self
            with
            phase := keygen.Phase.Seed,
            kept := o1,
            delta,
            sums := v,
            after_seed := (some after_seed)
        } ret
    ok (core.result.Result.Ok r1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with kept := o1 })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::check_seed]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.check_seed
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  let v ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let s := alloc.vec.Vec.deref v
  let v1 ← convert.weights self.channel.sid s
  let c ← binding.bind_weights self.channel v1
  keygen.Keygen.commit moulin_mpcengineEngineInst
    {
      self
        with
        channel := c,
        phase := keygen.Phase.SeedCommit,
        weights := v1,
        revealed := v
    }
    (Array.make 2#usize [
      moulin_mpc.labels.Echo.SeedCommit, moulin_mpc.labels.Echo.SeedOpen
      ])

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::reveal_key]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.reveal_key
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  let (r, mc) ← moulin_mpc.check.MacCheck.settle self.check self.channel landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.revealed
    let a ← convert.rho s
    let matrix ← moulin_core.fips.Matrix.expand a
    let (o, o1) := core.option.Option.take self.after_seed
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref self.sums
      let claims ← keygen.program.AfterSeed.claims val matrix self.weights s1
      let (round, self1) ←
        keygen.Keygen.reveal moulin_mpcengineEngineInst
          { self with after_seed := o1, check := mc } claims
      let f ← rounds.listed_mod_q moulin_mpc.parties.Side.Signers
      let v ← alloc.vec.Vec.push round.fields f
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self1.points.mod_q
      let s2 := alloc.vec.Vec.deref v1
      let v2 ← convert.listed self1.weights s2
      let s3 := alloc.vec.Vec.deref v2
      let v3 ←
        moulin_core.pack.write_values
          moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3
      let v4 ← alloc.vec.Vec.push round.data v3
      ok (core.result.Result.Ok { fields := v, data := v4 },
        { self1 with phase := keygen.Phase.Claims, matrix := (some matrix) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, { self with after_seed := o1, check := mc })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with check := mc })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::check_key]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.check_key
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (keygen.Keygen E))
  := do
  let v ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let v1 ←
    moulin_mpc.channel.Landed.listed
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar landed 1#usize
  let (round, self1) ←
    keygen.Keygen.commit moulin_mpcengineEngineInst
      {
        self
          with
          phase := keygen.Phase.ClaimsCommit, revealed := v, listed := v1
      }
      (Array.make 2#usize [
        moulin_mpc.labels.Echo.KeyCommit, moulin_mpc.labels.Echo.KeyOpen
        ])
  let c ← moulin_mpc.coins.Coins.erase self1.coins moulin_mpc.coins.Key.Check
  ok (round, { self1 with coins := c })

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::public_key]: loop body 0:
    Source: 'moulin/unaided/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.Keygen.public_key_loop.body
  (masked : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) masked i
    let i1 ← moulin_core.field.Fp.value f
    let f1 ← moulin_core.field.Fq.reduce i1
    let t1 ← alloc.vec.Vec.push t f1
    ok (cont (iter1, t1))

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::public_key]: loop 0:
    Source: 'moulin/unaided/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.Keygen.public_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (masked : alloc.vec.Vec moulin_core.field.Fp)
  (t : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, t1) => keygen.Keygen.public_key_loop.body masked iter1 t1)
    (iter, t)

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::public_key]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.public_key
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) :
  Result ((core.result.Result moulin_core.fips.PublicKey
    moulin_mpc.error.Abort) × (keygen.Keygen E))
  := do
  let i ← moulin_mpc.mac.KEYS + convert.CHECKS
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) self.revealed { start := i }
  let masked ← keygen.program.t_values s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) self.revealed { «end» := moulin_mpc.mac.KEYS }
  let s2 := alloc.vec.Vec.deref masked
  let r ← keygen.program.test_key s1 s2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := alloc.vec.Vec.len masked
    let t := alloc.vec.Vec.with_capacity moulin_core.field.Fq i1
    let i2 := alloc.vec.Vec.len masked
    let t1 ←
      keygen.Keygen.public_key_loop { start := 0#usize, «end» := i2 } masked t
    let (o, o1) := core.option.Option.take self.matrix
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let pk ← moulin_core.fips.PublicKey.new val t1
      ok (core.result.Result.Ok pk, { self with matrix := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_core.fips.PublicKey (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, { self with matrix := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_core.fips.PublicKey (core.convert.FromSame
        moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::store]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.store
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (keygen.Keygen E))
  := do
  let (r, mc) ← moulin_mpc.check.MacCheck.settle self.check self.channel landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self1) ←
      keygen.Keygen.public_key moulin_mpcengineEngineInst
        { self with check := mc }
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref self1.sums
      let a := Array.repeat 1280#usize moulin_core.field.Fp.ZERO
      let s1 ← lift (Array.to_slice a)
      let dq ← convert.dq s s1
      let i ← moulin_mpc.mac.KEYS + convert.CHECKS
      let tested ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) self1.revealed
          { start := moulin_mpc.mac.KEYS, «end» := i }
      let threshold ← committee.Committee.threshold self1.committee
      let s2 := alloc.vec.Vec.deref dq
      let s3 := alloc.vec.Vec.deref self1.listed
      let r2 ← convert.test tested self1.weights s2 s3 threshold
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let committee1 ← committee.Committee.hash self1.committee
        let bytes ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
        let (b, p, o, bytes1) ←
          if self1.channel.is_party
          then
            do
            let gk ←
              share.GroupKey.Insts.CoreCloneClone.clone
                {
                  committee := committee1,
                  «name» := self1.channel.digest,
                  key := val,
                  crs_seed := self1.prep.next_seed
                }
            let c ←
              committee.Committee.Insts.CoreCloneClone.clone self1.committee
            let i1 ← moulin_mpc.channel.Channel.index self1.channel
            let v ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
                self1.points.mod_p
            let s4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                moulin_core.field.Fp) v { «end» := share.SHARE_P }
            let s5 := alloc.vec.Vec.deref self1.delta
            let s6 ←
              convert.shifted moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
                s4 s5
            let v1 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)
                self1.points.mod_q
            let i2 ← share.SHARE_Q
            let s7 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                moulin_core.field.Fq) v1 { «end» := i2 }
            let s8 := alloc.vec.Vec.deref dq
            let s9 ←
              convert.shifted moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
                s7 s8
            let s10 ←
              deal.stored_keys self1.channel moulin_mpc.parties.Side.Signers
            let bytes2 ←
              share.Share.write
                {
                  «public» := gk,
                  committee := c,
                  index := i1,
                  mod_p := s6,
                  mod_q := s9,
                  keys := s10
                }
            ok (true, self1.points, some
              ({
                 «public» := gk,
                 committee := c,
                 index := i1,
                 mod_p := s6,
                 mod_q := s9,
                 keys := s10
               } : share.Share), bytes2)
          else ok (false, self1.points, self1.share, bytes)
        let v ← rounds.stored moulin_mpc.parties.Side.Signers
        let r3 ← moulin_mpc.channel.Round.silent v
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Store bytes1 r3),
          {
            self1
              with
              channel := { self1.channel with is_party := b },
              phase := keygen.Phase.Stored,
              points := p,
              «public» :=
                (some
                  {
                    committee := committee1,
                    «name» := self1.channel.digest,
                    key := val,
                    crs_seed := self1.prep.next_seed
                  }),
              share := o
          })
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
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.session.Next (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with check := mc })

/-- [moulin_unaided::keygen::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::share::Share, moulin_unaided::share::GroupKey> for moulin_unaided::keygen::Keygen<E>}::coordinator_result]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.coordinator_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) :
  Result ((core.result.Result share.GroupKey moulin_mpc.error.Abort) ×
    (keygen.Keygen E))
  := do
  let (o, o1) := core.option.Option.take self.public
  let r ← moulin_mpc.error.due o
  ok (r, { self with «public» := o1 })

/-- [moulin_unaided::keygen::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::share::Share, moulin_unaided::share::GroupKey> for moulin_unaided::keygen::Keygen<E>}::party_result]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.party_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) :
  Result ((core.result.Result share.Share moulin_mpc.error.Abort) ×
    (keygen.Keygen E))
  := do
  let (o, o1) := core.option.Option.take self.share
  let r ← moulin_mpc.error.due o
  ok (r, { self with share := o1 })

/-- [moulin_unaided::keygen::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::share::Share, moulin_unaided::share::GroupKey> for moulin_unaided::keygen::Keygen<E>}::hand_out]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.hand_out
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← committee.Committee.size self.committee
  moulin_mpc.prep.Prep.hand_out moulin_mpcengineEngineInst self.prep i sums

/-- [moulin_unaided::keygen::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::share::Share, moulin_unaided::share::GroupKey> for moulin_unaided::keygen::Keygen<E>}::step]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.step
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (keygen.Keygen E))
  := do
  match self.phase with
  | keygen.Phase.Nonces =>
    let (r, self1) ← keygen.Keygen.upload moulin_mpcengineEngineInst self crs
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
  | keygen.Phase.Upload =>
    let (r, self1) ← keygen.Keygen.deal moulin_mpcengineEngineInst self landed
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
  | keygen.Phase.Key =>
    let (r, self1) ←
      keygen.Keygen.multiply moulin_mpcengineEngineInst self crs landed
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
  | keygen.Phase.Products =>
    let (r, self1) ←
      keygen.Keygen.start_program moulin_mpcengineEngineInst self landed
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
  | keygen.Phase.DealTest =>
    let (r, self1) ←
      keygen.Keygen.test_dealt moulin_mpcengineEngineInst self crs landed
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
  | keygen.Phase.Program =>
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let s := alloc.vec.Vec.deref v
    let p ← moulin_mpc.program.Program.receive self.prep.program s
    let (r, self1) ←
      keygen.Keygen.run_program moulin_mpcengineEngineInst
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
  | keygen.Phase.FinalCheck round =>
    let i ← round + 1#usize
    let (r, self1) ←
      keygen.Keygen.final_check moulin_mpcengineEngineInst self i crs landed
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
  | keygen.Phase.Convert =>
    let (r, self1) ←
      keygen.Keygen.reveal_seed moulin_mpcengineEngineInst self landed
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
  | keygen.Phase.Seed =>
    let (r, self1) ←
      keygen.Keygen.check_seed moulin_mpcengineEngineInst self landed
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
  | keygen.Phase.SeedCommit =>
    let s ← lift (Array.to_slice (Std.Array.empty moulin_mpc.wire.Field))
    let (round, mc) ← moulin_mpc.check.MacCheck.impl.open self.check landed s
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round),
      { self with phase := keygen.Phase.SeedOpen, check := mc })
  | keygen.Phase.SeedOpen =>
    let (r, self1) ←
      keygen.Keygen.reveal_key moulin_mpcengineEngineInst self landed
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
  | keygen.Phase.Claims =>
    let (r, self1) ←
      keygen.Keygen.check_key moulin_mpcengineEngineInst self landed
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
  | keygen.Phase.ClaimsCommit =>
    let s ← lift (Array.to_slice (Std.Array.empty moulin_mpc.wire.Field))
    let (round, mc) ← moulin_mpc.check.MacCheck.impl.open self.check landed s
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round),
      { self with phase := keygen.Phase.ClaimsOpen, check := mc })
  | keygen.Phase.ClaimsOpen =>
    keygen.Keygen.store moulin_mpcengineEngineInst self landed
  | keygen.Phase.Stored =>
    ok (core.result.Result.Ok moulin_mpc.session.Next.Done, self)

/-- [moulin_unaided::keygen::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::share::Share, moulin_unaided::share::GroupKey> for moulin_unaided::keygen::Keygen<E>}::served]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.served
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) (crs : moulin_mpc.crs.Crs) :
  Result Bool
  := do
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  prepare.expanded crs self.channel l

/-- [moulin_unaided::keygen::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::share::Share, moulin_unaided::share::GroupKey> for moulin_unaided::keygen::Keygen<E>}::channel]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.channel
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : keygen.Keygen E) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel →
    keygen.Keygen E))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- Trait implementation: [moulin_unaided::keygen::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, moulin_unaided::share::Share, moulin_unaided::share::GroupKey> for moulin_unaided::keygen::Keygen<E>}]
    Source: 'moulin/unaided/src/keygen.rs' -/
@[reducible]
def _root_.moulin_unaided.keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey {E : Type}
  (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E) :
  moulin_mpc.session.Session (keygen.Keygen E) moulin_mpc.crs.Crs share.Share
  share.GroupKey := {
  channel :=
    keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.channel
    moulin_mpcengineEngineInst
  served := keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.served
    moulin_mpcengineEngineInst
  step := keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.step
    moulin_mpcengineEngineInst
  hand_out :=
    keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.hand_out
    moulin_mpcengineEngineInst
  party_result :=
    keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.party_result
    moulin_mpcengineEngineInst
  coordinator_result :=
    keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.coordinator_result
    moulin_mpcengineEngineInst
}

/-- [moulin_unaided::keygen::task_of]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.task_of
  (committee1 : committee.Committee) : Result moulin_mpc.task.Task := do
  let committee2 ← committee.Committee.hash committee1
  let signers ← committee.Committee.indices committee1
  ok
    {
      design := labels.NAME,
      kind := moulin_mpc.task.Kind.KeyGen,
      attempts := 0#u8,
      committee := committee2,
      signers,
      «name» := none,
      resharing := none
    }

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::coordinator]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.coordinator
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (committee1 : committee.Committee) :
  Result (core.result.Result ((moulin_mpc.session.Coordinator (keygen.Keygen
    E)) × (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let i ← committee.Committee.order committee1
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task (i = 0#u64)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let task ← keygen.task_of committee1
    let bytes ← moulin_mpc.task.Task.write task
    let c ← moulin_mpc.channel.Channel.coordinator task 0#usize none
    let c1 ← moulin_mpc.coins.Coins.none
    let r1 ← keygen.Keygen.new moulin_mpcengineEngineInst c committee1 c1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
      let first ← moulin_mpc.channel.Round.silent v
      let c2 ←
        moulin_mpc.session.Coordinator.begin
          (keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey
          moulin_mpcengineEngineInst) val first
      ok (core.result.Result.Ok (c2, bytes))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Coordinator (keygen.Keygen E)) × (alloc.vec.Vec
        Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Coordinator (keygen.Keygen E)) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::start]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.start
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (identity : committee.Identity)
  (committee1 : committee.Committee) (task : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (keygen.Keygen E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let i ← committee.Committee.order committee1
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task (i = 0#u64)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let due_task ← keygen.task_of committee1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) identity.coins
    let s := alloc.vec.Vec.deref v
    let coins ← moulin_mpc.coins.Coins.new s fresh
    let r1 ← moulin_mpc.task.Task.is due_task task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v1 ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
      let v2 ← moulin_mpc.coins.Coins.nonce coins due_task
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let first ← moulin_mpc.channel.Round.new v1 ret
      let r2 ← committee.Committee.place_of committee1 identity
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← committee.Committee.size committee1
        let i2 ← moulin_mpc.channel.PAIR_KEY * i1
        let v3 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
        let keys ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) v3
        let c ← moulin_mpc.channel.Channel.party due_task 0#usize val keys none
        let r3 ←
          keygen.Keygen.new moulin_mpcengineEngineInst c committee1 coins
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s1 := alloc.vec.Vec.deref val1.channel.parties.signers
          let l ←
            moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst
              val1.prep
          let b ← moulin_mpc.crs.Crs.holds crs none s1 l
          let r4 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v4 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) identity.kem
            let s2 := alloc.vec.Vec.deref v4
            let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
            let s3 ←
              moulin_core.secret.Secret.new
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) v5
            moulin_mpc.session.Party.begin
              (keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey
              moulin_mpcengineEngineInst) { val1 with kem_seed := s3 } first
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((moulin_mpc.session.Party (keygen.Keygen E)) × (alloc.vec.Vec
              Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((moulin_mpc.session.Party (keygen.Keygen E)) × (alloc.vec.Vec
            Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((moulin_mpc.session.Party (keygen.Keygen E)) × (alloc.vec.Vec
          Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party (keygen.Keygen E)) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Party (keygen.Keygen E)) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::party]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.party
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (identity : committee.Identity)
  (committee1 : committee.Committee) (task : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (keygen.Keygen E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let started ←
    keygen.Keygen.start moulin_mpcengineEngineInst crs identity committee1 task
      fresh
  let _ ← secret.erase fresh
  ok started

/-- [moulin_unaided::keygen::{moulin_unaided::keygen::Keygen<E>}::round]:
    Source: 'moulin/unaided/src/keygen.rs' -/
def _root_.moulin_unaided.keygen.Keygen.round
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (party : moulin_mpc.session.Party (keygen.Keygen E))
  (crs : moulin_mpc.crs.Crs) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_mpc.session.Step (share.Share ×
    share.Mark)) moulin_mpc.error.Abort) × (moulin_mpc.session.Party
    (keygen.Keygen E)))
  := do
  let (r, party1) ←
    moulin_mpc.session.Party.round
      (keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey
      moulin_mpcengineEngineInst) party crs incoming
  match r with
  | core.result.Result.Ok step =>
    let s ← share.marked step
    ok (core.result.Result.Ok s, party1)
  | core.result.Result.Err abort => ok (core.result.Result.Err abort, party1)

end moulin_unaided
