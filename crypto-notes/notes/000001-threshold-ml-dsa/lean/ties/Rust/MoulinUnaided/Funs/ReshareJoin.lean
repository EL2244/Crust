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
import Rust.MoulinUnaided.Funs.Placement
import Rust.MoulinUnaided.Funs.Reshare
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

/-- [moulin_unaided::reshare::join::handed_seed]: loop body 0:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.reshare.join.handed_seed_loop.body
  (landed : moulin_mpc.channel.Landed) (iter : core.ops.range.Range Std.Usize)
  (alike : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done alike)
  | some place =>
    let s ← moulin_mpc.channel.Landed.entry landed 0#usize place
    let s1 ← moulin_mpc.channel.Landed.entry landed 0#usize 0#usize
    let b ← moulin_mpc.channel.same s s1
    ok (cont (iter1, alike && b))

/-- [moulin_unaided::reshare::join::handed_seed]: loop 0:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
@[rust_loop]
def _root_.moulin_unaided.reshare.join.handed_seed_loop
  (iter : core.ops.range.Range Std.Usize) (landed : moulin_mpc.channel.Landed)
  (alike : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, alike1) => reshare.join.handed_seed_loop.body landed iter1
      alike1)
    (iter, alike)

/-- [moulin_unaided::reshare::join::handed_seed]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.handed_seed
  (landed : moulin_mpc.channel.Landed) :
  Result (core.result.Result (Array Std.U8 64#usize) moulin_mpc.error.Abort)
  := do
  let i ← moulin_mpc.channel.Landed.senders landed 0#usize
  let alike ←
    reshare.join.handed_seed_loop { start := 0#usize, «end» := i } landed true
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Echo alike
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← moulin_mpc.channel.Landed.entry landed 0#usize 0#usize
    let o ← moulin_core.hash.digest s
    moulin_mpc.error.due o
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.U8 64#usize) (core.convert.FromSame moulin_mpc.error.Abort)
      residual

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::opening]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.opening
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (round : Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result moulin_mpc.channel.Round
  := do
  let l ← placement.Placement.impl.layout self.placement
  let i := alloc.vec.Vec.len self.channel.parties.signers
  let fields ← rounds.reshare_opening moulin_mpcengineEngineInst round l i
  moulin_mpc.channel.Round.with_first fields data

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::follow]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.follow
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (phase : reshare.Phase)
  (fields : alloc.vec.Vec moulin_mpc.wire.Field) :
  Result (moulin_mpc.channel.Round × (reshare.join.Join E))
  := do
  let r ← moulin_mpc.channel.Round.silent fields
  ok (r, { self with phase })

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::upload]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.upload
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.join.Join E))
  := do
  let c ← moulin_mpc.coins.Coins.derive self.coins self.channel.sid
  let r ← deal.Encapsulated.new self.channel self.old self.new c
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, t) ← moulin_mpc.toss.Tosses.draw self.fourth self.channel c
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let c1 ← moulin_mpc.coins.Coins.erase c moulin_mpc.coins.Key.Early
      let c2 ← moulin_mpc.coins.Coins.erase c1 moulin_mpc.coins.Key.Dither
      let c3 ← moulin_mpc.coins.Coins.erase c2 moulin_mpc.coins.Key.Check
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ val1 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let round ←
        reshare.join.Join.opening moulin_mpcengineEngineInst
          { self with coins := c3, encapsulated := val, fourth := t } 1#usize
          ret
      let i := alloc.vec.Vec.len round.data
      let last ← i - 1#usize
      let s := alloc.vec.Vec.deref val.ciphertexts
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) round.data last
      let v1 := index_mut_back v
      ok (core.result.Result.Ok { round with data := v1 },
        {
          self
            with
            phase := reshare.Phase.Upload,
            coins := c3,
            encapsulated := val,
            fourth := t
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, { self with coins := c, encapsulated := val, fourth := t })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with coins := c })

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::set_keys]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.set_keys
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.join.Join E))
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
    let t ← moulin_mpc.toss.Tosses.keep self.fourth landed 0#usize
    let r1 ←
      reshare.join.Join.opening moulin_mpcengineEngineInst
        {
          self
            with
            channel := c,
            phase := reshare.Phase.Key,
            kem_seed := s2,
            encapsulated := e,
            fourth := t
        } 2#usize (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r1,
      {
        self
          with
          channel := c,
          phase := reshare.Phase.Key,
          kem_seed := s2,
          encapsulated := e,
          fourth := t
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with channel := c, encapsulated := e })

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::take_dealt]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.take_dealt
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.join.Join E))
  := do
  let i ← moulin_mpc.channel.Landed.count landed
  let i1 ← i - 1#usize
  let (r, p) ← deal.Points.add_dealt self.points self.channel landed i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ← moulin_mpc.toss.Tosses.opening self.fourth 4#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
        Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r1 ←
      reshare.join.Join.opening moulin_mpcengineEngineInst
        { self with phase := reshare.Phase.Products, points := p } 3#usize ret
    ok (core.result.Result.Ok r1,
      { self with phase := reshare.Phase.Products, points := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with points := p })

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::list_mod_p]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.list_mod_p
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (reshare.join.Join E))
  := do
  let r ← moulin_mpc.toss.Tosses.open self.fourth self.channel landed 4#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← keygen.program.dealing_weights val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1
      let c ← binding.bind_vectors self.channel s
      let r2 ← deal.Points.test_values self.points val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v ← rounds.deal_test moulin_mpc.parties.Side.New 0#usize
        let y ←
          lift (Std.Array.to_slice
            (Array.make 2#usize [ alloc.vec.Vec.new Std.U8, val2 ] : Array
            (alloc.vec.Vec Std.U8) 2#usize))
        let ret := alloc.slice.Slice.into_vec y
        let r3 ← moulin_mpc.channel.Round.with_first v ret
        ok (core.result.Result.Ok r3,
          { self with channel := c, phase := reshare.Phase.DealTest })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r3, { self with channel := c })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::final_check]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.final_check
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (round : Std.Usize) :
  Result (moulin_mpc.channel.Round × (reshare.join.Join E))
  := do
  if round = moulin_mpc.prep.CHECK_ROUNDS
  then
    let f ← rounds.loading
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    reshare.join.Join.follow moulin_mpcengineEngineInst self reshare.Phase.Load
      ret
  else
    let l ← placement.Placement.impl.layout self.placement
    let i := alloc.vec.Vec.len self.channel.parties.signers
    let fields ←
      moulin_mpc.rounds.final_check moulin_mpcengineEngineInst round l i
    reshare.join.Join.follow moulin_mpcengineEngineInst self
      (reshare.Phase.FinalCheck round) fields

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::take_seed]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.take_seed
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (landed : moulin_mpc.channel.Landed) :
  Result (moulin_mpc.channel.Round × (reshare.join.Join E))
  := do
  let v ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let s := alloc.vec.Vec.deref v
  let v1 ← convert.weights self.channel.sid s
  let c ← binding.bind_weights self.channel v1
  let e ← Array.index_usize reshare.SEED_CHECK 0#usize
  let f ← moulin_mpc.rounds.check_commit e
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
      moulin_mpc.wire.Field 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  reshare.join.Join.follow moulin_mpcengineEngineInst
    { self with channel := c, weights := v1 } reshare.Phase.SeedCommit ret

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::list_mod_q]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.list_mod_q
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) :
  Result (moulin_mpc.channel.Round × (reshare.join.Join E))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.points.mod_q
  let s := alloc.vec.Vec.deref v
  let v1 ← convert.listed self.weights s
  let s1 := alloc.vec.Vec.deref v1
  let listed ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s1
  let e ← Array.index_usize reshare.SUMS_CHECK 1#usize
  let f ← moulin_mpc.rounds.check_open e
  let f1 ← rounds.listed_mod_q moulin_mpc.parties.Side.New
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ f, f1 ] : Array
      moulin_mpc.wire.Field 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let y1 ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [ alloc.vec.Vec.new Std.U8, listed ] : Array
      (alloc.vec.Vec Std.U8) 2#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let r ← moulin_mpc.channel.Round.new ret ret1
  ok (r, { self with phase := reshare.Phase.SumsOpen })

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::store]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.store
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (reshare.join.Join E))
  := do
  let r ← reshare.join.handed_seed landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← placement.KEY_WITH_MACS
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) self.sums { start := i }
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fp) self.sums { «end» := convert.BASE }
    let dq ← convert.dq s s1
    let committee1 ← committee.Committee.hash self.new
    let key ←
      moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone self.public.key
    let c ← committee.Committee.Insts.CoreCloneClone.clone self.new
    let i1 ← moulin_mpc.channel.Channel.index self.channel
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.mod_p
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fp) v { «end» := share.SHARE_P }
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fp) self.sums { «end» := share.SHARE_P }
    let s4 ←
      convert.shifted moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2 s3
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.points.mod_q
    let i2 ← share.SHARE_Q
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fq) v1 { «end» := i2 }
    let s6 := alloc.vec.Vec.deref dq
    let s7 ←
      convert.shifted moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s5 s6
    let s8 ← deal.stored_keys self.channel moulin_mpc.parties.Side.New
    let bytes ←
      share.Share.write
        {
          «public» :=
            {
              committee := committee1,
              «name» := self.channel.digest,
              key,
              crs_seed := val
            },
          committee := c,
          index := i1,
          mod_p := s4,
          mod_q := s7,
          keys := s8
        }
    let v2 ← rounds.stored moulin_mpc.parties.Side.New
    let r1 ← moulin_mpc.channel.Round.silent v2
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Store bytes r1),
      {
        self
          with
          phase := reshare.Phase.Stored,
          share :=
            (some
              {
                «public» :=
                  {
                    committee := committee1,
                    «name» := self.channel.digest,
                    key,
                    crs_seed := val
                  },
                committee := c,
                index := i1,
                mod_p := s4,
                mod_q := s7,
                keys := s8
              })
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.session.Next (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [moulin_unaided::reshare::join::{impl moulin_mpc::session::Session<(), moulin_unaided::share::Share, ()> for moulin_unaided::reshare::join::Join<E>}::coordinator_result]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.coordinator_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (reshare.join.Join
    E))
  := do
  ok (core.result.Result.Err moulin_mpc.error.Abort.OutOfTurn, self)

/-- [moulin_unaided::reshare::join::{impl moulin_mpc::session::Session<(), moulin_unaided::share::Share, ()> for moulin_unaided::reshare::join::Join<E>}::party_result]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.party_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) :
  Result ((core.result.Result share.Share moulin_mpc.error.Abort) ×
    (reshare.join.Join E))
  := do
  let (o, o1) := core.option.Option.take self.share
  let r ← moulin_mpc.error.due o
  ok (r, { self with share := o1 })

/-- [moulin_unaided::reshare::join::{impl moulin_mpc::session::Session<(), moulin_unaided::share::Share, ()> for moulin_unaided::reshare::join::Join<E>}::hand_out]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.hand_out
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (s : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  ok (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.field.Fp))

/-- [moulin_unaided::reshare::join::{impl moulin_mpc::session::Session<(), moulin_unaided::share::Share, ()> for moulin_unaided::reshare::join::Join<E>}::step]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.step
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) (_ : Unit) (landed : moulin_mpc.channel.Landed)
  :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (reshare.join.Join E))
  := do
  match self.phase with
  | reshare.Phase.Nonces =>
    let (r, self1) ← reshare.join.Join.upload moulin_mpcengineEngineInst self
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
      reshare.join.Join.set_keys moulin_mpcengineEngineInst self landed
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
      reshare.join.Join.take_dealt moulin_mpcengineEngineInst self landed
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
      reshare.join.Join.list_mod_p moulin_mpcengineEngineInst self landed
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
    let i ← committee.Committee.threshold self.new
    let r ← deal.test_degree landed i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let f ← moulin_mpc.wire.Field.values 0#usize
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let (round, self1) ←
        reshare.join.Join.follow moulin_mpcengineEngineInst self
          reshare.Phase.Program ret
      ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self)
  | reshare.Phase.Program =>
    let (round, self1) ←
      reshare.join.Join.final_check moulin_mpcengineEngineInst self 0#usize
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
  | reshare.Phase.FinalCheck round =>
    let i ← round + 1#usize
    let (round1, self1) ←
      reshare.join.Join.final_check moulin_mpcengineEngineInst self i
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round1), self1)
  | reshare.Phase.Load =>
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let f ← rounds.seed
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (round, self1) ←
      reshare.join.Join.follow moulin_mpcengineEngineInst
        { self with sums := v } reshare.Phase.Seed ret
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
  | reshare.Phase.Seed =>
    let (round, self1) ←
      reshare.join.Join.take_seed moulin_mpcengineEngineInst self landed
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
  | reshare.Phase.SeedCommit =>
    let e ← Array.index_usize reshare.SEED_CHECK 1#usize
    let f ← moulin_mpc.rounds.check_open e
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (round, self1) ←
      reshare.join.Join.follow moulin_mpcengineEngineInst self
        reshare.Phase.SeedOpen ret
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
  | reshare.Phase.SeedOpen =>
    let v ← rounds.conversion_sums
    let (round, self1) ←
      reshare.join.Join.follow moulin_mpcengineEngineInst self
        reshare.Phase.Sums v
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
  | reshare.Phase.Sums =>
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let e ← Array.index_usize reshare.SUMS_CHECK 0#usize
    let f ← moulin_mpc.rounds.check_commit e
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (round, self1) ←
      reshare.join.Join.follow moulin_mpcengineEngineInst
        { self with tested := v } reshare.Phase.SumsCommit ret
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
  | reshare.Phase.SumsCommit =>
    let (round, self1) ←
      reshare.join.Join.list_mod_q moulin_mpcengineEngineInst self
    ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
  | reshare.Phase.SumsOpen =>
    let s := alloc.vec.Vec.deref self.sums
    let s1 := alloc.vec.Vec.deref self.tested
    let i ← committee.Committee.threshold self.new
    let r ← reshare.test_mod_q s self.weights s1 landed i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let f ← rounds.handed
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let (round, self1) ←
        reshare.join.Join.follow moulin_mpcengineEngineInst self
          reshare.Phase.Handed ret
      ok (core.result.Result.Ok (moulin_mpc.session.Next.Round round), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.session.Next (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self)
  | reshare.Phase.Handed =>
    reshare.join.Join.store moulin_mpcengineEngineInst self landed
  | reshare.Phase.Stored =>
    ok (core.result.Result.Ok moulin_mpc.session.Next.Done, self)

/-- [moulin_unaided::reshare::join::{impl moulin_mpc::session::Session<(), moulin_unaided::share::Share, ()> for moulin_unaided::reshare::join::Join<E>}::channel]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.channel
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : reshare.join.Join E) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel →
    reshare.join.Join E))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- Trait implementation: [moulin_unaided::reshare::join::{impl moulin_mpc::session::Session<(), moulin_unaided::share::Share, ()> for moulin_unaided::reshare::join::Join<E>}]
    Source: 'moulin/unaided/src/reshare/join.rs' -/
@[reducible]
def _root_.moulin_unaided.reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple {E : Type}
  (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E) :
  moulin_mpc.session.Session (reshare.join.Join E) Unit share.Share Unit := {
  channel :=
    reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.channel
    moulin_mpcengineEngineInst
  served := moulin_mpc.session.Session.served.default share.Share Unit
  step := reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.step
    moulin_mpcengineEngineInst
  hand_out :=
    reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.hand_out
    moulin_mpcengineEngineInst
  party_result :=
    reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.party_result
    moulin_mpcengineEngineInst
  coordinator_result :=
    reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple.coordinator_result
    moulin_mpcengineEngineInst
}

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::start]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.start
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (identity : committee.Identity) (old : committee.Committee)
  (key : share.GroupKey) (new : committee.Committee) (task : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (reshare.join.Join E))
    × (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let r ← reshare.admit old key new task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) identity.coins
    let s := alloc.vec.Vec.deref v
    let coins ← moulin_mpc.coins.Coins.new s fresh
    let i := alloc.vec.Vec.len val.signers
    let r1 ← committee.Committee.place_of new identity
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let place ← i + val1
      let task_hash ← moulin_mpc.task.Task.hash val
      let i1 := alloc.vec.Vec.len val.signers
      let i2 ← committee.Committee.size new
      let i3 ← i1 + i2
      let i4 ← moulin_mpc.channel.PAIR_KEY * i3
      let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
      let keys ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v1
      let v2 ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.All
      let v3 ← moulin_mpc.coins.Coins.nonce coins val
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v3 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let first ← moulin_mpc.channel.Round.new v2 ret
      let i5 ← committee.Committee.size new
      let c ←
        moulin_mpc.channel.Channel.party val i5 place keys (some key.crs_seed)
      let c1 ← committee.Committee.Insts.CoreCloneClone.clone old
      let c2 ← committee.Committee.Insts.CoreCloneClone.clone new
      let gk ← share.GroupKey.Insts.CoreCloneClone.clone key
      let p ← placement.Placement.reshare
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) identity.kem
      let s1 := alloc.vec.Vec.deref v4
      let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let s2 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v5
      let e ← deal.Encapsulated.none
      let t ← moulin_mpc.toss.Tosses.new 4#u8 1#usize
      let p1 ← deal.Points.zero
      moulin_mpc.session.Party.begin
        (reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple
        moulin_mpcengineEngineInst)
        {
          channel := c,
          phase := reshare.Phase.Nonces,
          task_hash,
          old := c1,
          new := c2,
          «public» := gk,
          placement := p,
          coins,
          kem_seed := s2,
          encapsulated := e,
          fourth := t,
          points := p1,
          sums := (alloc.vec.Vec.new moulin_core.field.Fp),
          weights := (alloc.vec.Vec.new (Array Std.I16 1280#usize)),
          tested := (alloc.vec.Vec.new moulin_core.field.Fp),
          share := none,
          engine := ()
        } first
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party (reshare.join.Join E)) × (alloc.vec.Vec
        Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Party (reshare.join.Join E)) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::party]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.party
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (identity : committee.Identity) (old : committee.Committee)
  (key : share.GroupKey) (new : committee.Committee) (task : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (reshare.join.Join E))
    × (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let started ←
    reshare.join.Join.start moulin_mpcengineEngineInst identity old key new
      task fresh
  let _ ← secret.erase fresh
  ok started

/-- [moulin_unaided::reshare::join::{moulin_unaided::reshare::join::Join<E>}::round]:
    Source: 'moulin/unaided/src/reshare/join.rs' -/
def _root_.moulin_unaided.reshare.join.Join.round
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (party : moulin_mpc.session.Party (reshare.join.Join E))
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_mpc.session.Step (share.Share ×
    share.Mark)) moulin_mpc.error.Abort) × (moulin_mpc.session.Party
    (reshare.join.Join E)))
  := do
  let (r, party1) ←
    moulin_mpc.session.Party.round
      (reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple
      moulin_mpcengineEngineInst) party () incoming
  match r with
  | core.result.Result.Ok step =>
    let s ← share.marked step
    ok (core.result.Result.Ok s, party1)
  | core.result.Result.Err abort => ok (core.result.Result.Err abort, party1)

end moulin_unaided
