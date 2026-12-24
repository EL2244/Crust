-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Committee
import Rust.MoulinMajority.Funs.Deal
import Rust.MoulinMajority.Funs.Extension
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.Open
import Rust.MoulinMajority.Funs.Pairs
import Rust.MoulinMajority.Funs.Prepare
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.Wire
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::new]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.new
  (task : committee.Task) («from» : committee.Shared)
  («to» : committee.Committee)
  (t : (channel.Channel × pairs.Greeting × ((alloc.vec.Vec wire.Field) ×
  (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))) :
  Result (reshare.Reshare × (alloc.vec.Vec Std.U8))
  := do
  let (ch, greeting, first) := t
  let (message, ch1) ← channel.Channel.send ch first
  let a := Array.repeat 64#usize 0#u8
  let c ← committee.Committee.Insts.CoreCloneClone.clone «to»
  let pk ← moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone «from».key
  let p ← deal.none
  let p1 ← deal.none
  let p2 ← deal.none
  let p3 ← deal.none
  ok
    ({
       ch := ch1,
       task,
       next := { «name» := a, committee := c, key := pk },
       greeting,
       own := (Array.make 2#usize [ p, p1 ]),
       held := p2,
       coins := p3,
       sums :=
         (alloc.vec.Vec.new
           moulin_core.field.Fp,
           alloc.vec.Vec.new
           moulin_core.field.Fq)
     }, message)

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::follow]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.follow
  (task : committee.Task) («from» : committee.Shared)
  («to» : committee.Committee) :
  Result reshare.Reshare
  := do
  let g ← group.Group.Insts.CoreCloneClone.clone task.group
  let c ← channel.Channel.follower g
  let g1 ← pairs.Greeting.Insts.CoreDefaultDefault.default
  let s ← channel.empty
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let p ← pairs.Greeting.fields task.group s s1
  let t ← committee.Task.Insts.CoreCloneClone.clone task
  let (r, _) ← reshare.Reshare.new t «from» «to» (c, g1, p)
  ok r

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::land]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.land
  (self : reshare.Reshare) (incoming : Slice Std.U8) :
  Result ((core.result.Result wire.Landed Abort) × reshare.Reshare)
  := do
  if self.ch.round = 1#usize
  then
    let (r, c) ← channel.Channel.open self.ch self.task incoming
    ok (r, { self with ch := c })
  else
    let (r, c) ← channel.Channel.take self.ch incoming
    ok (r, { self with ch := c })

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::echo]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.echo
  (self : reshare.Reshare) («name» : Slice Std.U8) («from» : Slice Std.Usize)
  («to» : Slice Std.Usize) (form : Slice moulin_core.pack.Vector) :
  Result wire.Field
  := do
  wire.Field.new self.ch.group wire.Route.Echo «name» «from» «to» form

/-- [moulin_majority::reshare::plus]: loop body 0:
    Source: 'moulin/majority/src/reshare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.reshare.plus_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (masks : Slice F) (sums : Slice F) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize masks i
    let t1 ← Slice.index_usize sums i
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out t2
    ok (cont (iter1, out1))

/-- [moulin_majority::reshare::plus]: loop 0:
    Source: 'moulin/majority/src/reshare.rs' -/
@[rust_loop]
def _root_.moulin_majority.reshare.plus_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (masks : Slice F) (sums : Slice F)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => reshare.plus_loop.body moulin_corefieldScalarInst
      masks sums iter1 out1)
    (iter, out)

/-- [moulin_majority::reshare::plus]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.plus
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (masks : Slice F) (sums : Slice F) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let v := alloc.vec.Vec.with_capacity F count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i := Slice.len masks
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i count
  reshare.plus_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } masks sums out

/-- [moulin_majority::reshare::agree]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.agree
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (ch : channel.Channel) (landed : wire.Landed)
  (v : Std.Usize) (coin : Slice F) (sums : Slice F) :
  Result (core.result.Result Bool Abort)
  := do
  let r ← open.listed moulin_corefieldScalarInst ch landed v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v1 ← group.Group.news ch.group
    let s := alloc.vec.Vec.deref v1
    let r1 ←
      open.at_zero moulin_corefieldScalarInst ch.group landed 0#usize v s
        ch.group.new_f
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let e ← extension.Ext.at N moulin_corefieldScalarInst coin 0#usize
      let s1 ← lift (Array.to_slice (Std.Array.empty F))
      let due ←
        open.fit_sum moulin_corefieldScalarInst
          (extension.Ext.Insts.Moulin_coreFieldElement N
          moulin_corefieldScalarInst) e s1 sums
      let s2 := alloc.vec.Vec.deref val
      let e1 ← extension.Ext.at N moulin_corefieldScalarInst s2 0#usize
      let s3 := alloc.vec.Vec.deref val1
      let e2 ← extension.Ext.at N moulin_corefieldScalarInst s3 0#usize
      let e3 ←
        extension.Ext.Insts.CoreOpsArithSubExtExt.sub
          moulin_corefieldScalarInst e1 e2
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) due
      let s4 := alloc.vec.Vec.deref v2
      let e4 ← extension.Ext.at N moulin_corefieldScalarInst s4 0#usize
      let b ←
        extension.Ext.Insts.CoreCmpPartialEqExt.eq
          moulin_corefieldScalarInst.corecmpPartialEqInst e3 e4
      ok (core.result.Result.Ok b)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Bool (core.convert.FromSame Abort) residual

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::store]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.store
  (self : reshare.Reshare) (landed : wire.Landed) :
  Result ((core.result.Result (Step (Option committee.Share)) Abort) ×
    reshare.Reshare)
  := do
  let (s, s1) := self.coins
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s2 := alloc.vec.Vec.deref v
  let (v1, v2) := self.sums
  let s3 := alloc.vec.Vec.deref v1
  let r ←
    reshare.agree 16#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      self.ch landed 0#usize s2 s3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
    let s4 := alloc.vec.Vec.deref v3
    let s5 := alloc.vec.Vec.deref v2
    let r1 ←
      reshare.agree 32#usize moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
        self.ch landed 1#usize s4 s5
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let val2 ← if val
                 then ok val1
                 else ok false
      let r2 ← require val2 Abort.FalseRelation
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (s6, s7) := self.held
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s6
        let s8 := alloc.vec.Vec.deref v4
        let s9 := alloc.vec.Vec.deref v1
        let mod_p ←
          reshare.plus moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s8 s9
            committee.SHARE
        let v5 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s7
        let s10 := alloc.vec.Vec.deref v5
        let s11 := alloc.vec.Vec.deref v2
        let i ← moulin_core.fips.LEN_L
        let mod_q ←
          reshare.plus moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s10
            s11 i
        let v6 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) self.ch.pair_keys
        let i1 := alloc.vec.Vec.len v6
        let i2 := alloc.vec.Vec.len self.ch.group.old
        let i3 ← committee.KEY * i2
        let first ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i3
        let v7 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) self.ch.pair_keys
        let s12 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) v7 { start := first }
        let v8 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s12
        let pair_keys ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) v8
        let index ← group.Group.point self.ch.group self.ch.me
        let news ← group.Group.news self.ch.group
        let s13 ←
          committee.Shared.Insts.CoreCloneClone.clone
            { self.next with «name» := self.ch.view }
        let s14 ←
          lift (Array.to_slice
            (Array.make 6#usize [
              115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8
              ]))
        let s15 := alloc.vec.Vec.deref news
        let s16 := alloc.vec.Vec.deref news
        let s17 ←
          lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
        let f ←
          reshare.Reshare.echo
            { self with next := { self.next with «name» := self.ch.view } } s14
            s15 s16 s17
        let s18 ← channel.empty
        let p ← channel.single f s18
        let (v9, c) ← channel.Channel.send self.ch p
        ok (core.result.Result.Ok (Step.Done (some
          { «public» := s13, index, mod_p, mod_q, pair_keys }) v9),
          {
            self
              with
              ch := c, next := { self.next with «name» := self.ch.view }
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Step (Option committee.Share)) (core.convert.FromSame Abort)
            residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step (Option committee.Share)) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Step (Option committee.Share)) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::combined]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.combined
  (self : reshare.Reshare) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let (s, s1) := self.coins
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s2 := alloc.vec.Vec.deref v
  let e ←
    extension.Ext.at 16#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      s2 0#usize
  let s3 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
  let (s4, s5) := self.held
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
  let s6 := alloc.vec.Vec.deref v1
  let s7 ←
    open.fit_sum moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      (extension.Ext.Insts.Moulin_coreFieldElement 16#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) e s3 s6
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s7
  let s8 := alloc.vec.Vec.deref v2
  let points ←
    channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s8
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
  let s9 := alloc.vec.Vec.deref v3
  let e1 ←
    extension.Ext.at 32#usize moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
      s9 0#usize
  let s10 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fq))
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s5
  let s11 := alloc.vec.Vec.deref v4
  let mod_q ←
    open.fit_sum moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
      (extension.Ext.Insts.Moulin_coreFieldElement 32#usize
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar) e1 s10 s11
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) mod_q
  let s12 := alloc.vec.Vec.deref v5
  let s13 ← channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s12
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s13
  let s14 := alloc.vec.Vec.deref v6
  moulin_core.secret.SecretVec.extend_from_slice
    U8.Insts.ZeroizeDefaultIsZeroes points s14

/-- [moulin_majority::reshare::COINS]
    Source: 'moulin/majority/src/reshare.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.reshare.COINS : Array Std.Usize 2#usize :=
  Array.make 2#usize [ suite.RESHARE_D, suite.RESHARE_DQ ]

/-- [moulin_majority::reshare::ELEMENTS]
    Source: 'moulin/majority/src/reshare.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.reshare.ELEMENTS : Result (Array moulin_core.pack.Vector 2#usize) := do
  let i ← Array.index_usize reshare.COINS 0#usize
  let v ← moulin_core.pack.Vector.values i
  let i1 ← Array.index_usize reshare.COINS 1#usize
  let v1 ← moulin_core.pack.Vector.values_q i1
  ok (Array.make 2#usize [ v, v1 ])

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::rows]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.rows
  (self : reshare.Reshare) (landed : wire.Landed) :
  Result ((core.result.Result (Step (Option committee.Share)) Abort) ×
    reshare.Reshare)
  := do
  let r ←
    open.listed moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.ch
      landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
    let r1 ←
      open.listed moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self.ch
        landed 1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) val1
      let b ← channel.Channel.is_party self.ch
      let points ←
        if b
        then reshare.Reshare.combined { self with coins := (s, s1) }
        else channel.empty
      let i ← group.Group.size self.ch.group
      let all ← group.span 0#usize i
      let news ← group.Group.news self.ch.group
      let s2 ←
        lift (Array.to_slice
          (Array.make 4#usize [ 114#u8, 111#u8, 119#u8, 115#u8 ]))
      let s3 := alloc.vec.Vec.deref all
      let s4 := alloc.vec.Vec.deref news
      let a ← reshare.ELEMENTS
      let s5 ← lift (Array.to_slice a)
      let f ← reshare.Reshare.echo { self with coins := (s, s1) } s2 s3 s4 s5
      let p ← channel.single f points
      let (message, c) ← channel.Channel.send self.ch p
      let v ← group.Group.olds c.group
      let s6 := alloc.vec.Vec.deref v
      let b1 ← channel.Channel.among c s6
      if b1
      then
        let c1 ← channel.Channel.close c
        let p1 ← deal.none
        ok (core.result.Result.Ok (Step.Done none message),
          { self with ch := c1, held := p1, coins := (s, s1) })
      else
        ok (core.result.Result.Ok (Step.Send message),
          { self with ch := c, coins := (s, s1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step (Option committee.Share)) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Step (Option committee.Share)) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::coin]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.coin
  (self : reshare.Reshare) (landed : wire.Landed) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × reshare.Reshare)
  := do
  let v ←
    wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
      0#usize 0#usize
  let v1 ←
    wire.Landed.values moulin_core.field.Fq.Insts.Moulin_coreFieldScalar landed
      0#usize 1#usize
  let (s, s1) := self.coins
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s2 := alloc.vec.Vec.deref v2
  let points ←
    channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
  let s3 := alloc.vec.Vec.deref v3
  let s4 ← channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v4
  let points1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      U8.Insts.ZeroizeDefaultIsZeroes points s5
  let olds ← group.Group.olds self.ch.group
  let i ← group.Group.size self.ch.group
  let all ← group.span 0#usize i
  let s6 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
  let s7 := alloc.vec.Vec.deref olds
  let s8 := alloc.vec.Vec.deref all
  let a ← reshare.ELEMENTS
  let s9 ← lift (Array.to_slice a)
  let f ← reshare.Reshare.echo { self with sums := (v, v1) } s6 s7 s8 s9
  let p ← channel.single f points1
  ok (p, { self with sums := (v, v1) })

/-- [moulin_majority::reshare::DEALS]
    Source: 'moulin/majority/src/reshare.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.reshare.DEALS : Result (Array deal.Deal 2#usize) := do
  let i ← Array.index_usize reshare.COINS 0#usize
  let i1 ← 2#usize * i
  let i2 ← Array.index_usize reshare.COINS 1#usize
  let i3 ← 2#usize * i2
  let i4 ← Array.index_usize reshare.COINS 0#usize
  let i5 ← committee.SHARE + i4
  let i6 ← Array.index_usize reshare.COINS 1#usize
  let i7 ← moulin_core.fips.LEN_L
  let i8 ← i7 + i6
  ok
    (Array.make 2#usize [
      { kept := false, counts := (Array.make 2#usize [ i1, i3 ]) },
      { kept := true, counts := (Array.make 2#usize [ i5, i8 ]) }
      ])

/-- [moulin_majority::reshare::term]: loop body 0:
    Source: 'moulin/majority/src/reshare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.reshare.term_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (held : Slice F) (weight : F) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize held i
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul weight t
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out
    let t2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i
    let t3 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t1 t2
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) v1 i
    let v2 := index_mut_back t3
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [moulin_majority::reshare::term]: loop 0:
    Source: 'moulin/majority/src/reshare.rs' -/
@[rust_loop]
def _root_.moulin_majority.reshare.term_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) (weight : F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => reshare.term_loop.body moulin_corefieldScalarInst
      held weight iter1 out1)
    (iter, out)

/-- [moulin_majority::reshare::term]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.term
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (held : Slice F) (own : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let olds ← group.Group.olds ch.group
  let _ ← reshare.DEALS
  let a ← reshare.DEALS
  let d ← Array.index_usize a 1#usize
  let out ← deal.Deal.part moulin_corefieldScalarInst d ch own
  let s := alloc.vec.Vec.deref olds
  let weight ← group.Group.weight moulin_corefieldScalarInst ch.group s ch.me
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out
  let i := alloc.vec.Vec.len v
  let out1 ←
    reshare.term_loop moulin_corefieldScalarInst
      { start := 0#usize, «end» := i } held out weight
  let s1 := alloc.vec.Vec.deref olds
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ←
    channel.Channel.pad moulin_corefieldScalarInst ch (Rust.toStr "") 0#usize s1 s2
  let v2 := deref_mut_back1 s3
  ok (deref_mut_back v2)

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::terms]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.terms
  (self : reshare.Reshare) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let (s, s1) := self.held
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s2 := alloc.vec.Vec.deref v
  let (s3, _) ← Array.index_usize self.own 1#usize
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
  let s4 := alloc.vec.Vec.deref v1
  let s5 ←
    reshare.term moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.ch s2
      s4
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s5
  let s6 := alloc.vec.Vec.deref v2
  let points ←
    channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s6
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
  let s7 := alloc.vec.Vec.deref v3
  let (_, s8) ← Array.index_usize self.own 1#usize
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s8
  let s9 := alloc.vec.Vec.deref v4
  let s10 ←
    reshare.term moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self.ch s7
      s9
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s10
  let s11 := alloc.vec.Vec.deref v5
  let s12 ← channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s11
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s12
  let s13 := alloc.vec.Vec.deref v6
  moulin_core.secret.SecretVec.extend_from_slice
    U8.Insts.ZeroizeDefaultIsZeroes points s13

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::sum]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.sum
  (self : reshare.Reshare) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × reshare.Reshare)
  := do
  let olds ← group.Group.olds self.ch.group
  let s := alloc.vec.Vec.deref olds
  let b ← channel.Channel.among self.ch s
  let points ← if b
               then reshare.Reshare.terms self
               else channel.empty
  let p ← deal.none
  let p1 ← deal.none
  let i ← Array.index_usize reshare.COINS 0#usize
  let i1 ← committee.SHARE + i
  let v ← moulin_core.pack.Vector.values i1
  let i2 ← Array.index_usize reshare.COINS 1#usize
  let i3 ← moulin_core.fips.LEN_L
  let i4 ← i3 + i2
  let v1 ← moulin_core.pack.Vector.values_q i4
  let s1 := alloc.vec.Vec.deref olds
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  let f ← wire.Field.plain self.ch.group wire.Route.Sum s1 s2
  let p2 ← channel.single f points
  ok (p2, { self with own := (Array.make 2#usize [ p, p1 ]) })

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::deal]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.deal
  (self : reshare.Reshare) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    reshare.Reshare)
  := do
  let (g, g1) ←
    core.mem.take pairs.Greeting.Insts.CoreDefaultDefault self.greeting
  let (r, c) ← pairs.Greeting.finish g self.ch self.task landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let _ ← reshare.DEALS
    let a ← reshare.DEALS
    let d ← Array.index_usize a 0#usize
    let p ← deal.Deal.send d c
    let _ ← reshare.DEALS
    let a1 ← reshare.DEALS
    let d1 ← Array.index_usize a1 1#usize
    let p1 ← deal.Deal.send d1 c
    let (a2, first) := p
    let (b, second) := p1
    let _ ← reshare.DEALS
    let a3 ← reshare.DEALS
    let d2 ← Array.index_usize a3 0#usize
    let f ← deal.Deal.field d2 c.group
    let (fields, entries) ← channel.single f first
    let _ ← reshare.DEALS
    let a4 ← reshare.DEALS
    let d3 ← Array.index_usize a4 1#usize
    let f1 ← deal.Deal.field d3 c.group
    let fields1 ← alloc.vec.Vec.push fields f1
    let entries1 ← alloc.vec.Vec.push entries second
    ok (core.result.Result.Ok (fields1, entries1),
      {
        self
          with
          ch := c, greeting := g1, own := (Array.make 2#usize [ a2, b ])
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, { self with ch := c, greeting := g1 })

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::dealt]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.dealt
  (self : reshare.Reshare) (landed : wire.Landed) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × reshare.Reshare)
  := do
  let i ← group.Group.size self.ch.group
  let all ← group.span 0#usize i
  let _ ← reshare.DEALS
  let a ← reshare.DEALS
  let d ← Array.index_usize a 0#usize
  let p ← Array.index_usize self.own 0#usize
  let plain1 ← deal.Deal.take d self.ch p landed 0#usize
  let _ ← reshare.DEALS
  let a1 ← reshare.DEALS
  let d1 ← Array.index_usize a1 1#usize
  let p1 ← Array.index_usize self.own 1#usize
  let kept ← deal.Deal.take d1 self.ch p1 landed 1#usize
  let (s, s1) := plain1
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let b ← alloc.vec.Vec.is_empty Global v
  let (p2, p3) ←
    if b
    then ok (kept, self.coins)
    else
      do
      let (s2, s3) := self.held
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
      let i1 ← Array.index_usize reshare.COINS 0#usize
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          moulin_core.field.Fp) v1 { start := i1 }
      let s5 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes s2 s4
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
      let i2 ← Array.index_usize reshare.COINS 1#usize
      let s6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          moulin_core.field.Fq) v2 { start := i2 }
      let s7 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes s3 s6
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
      let i3 ← Array.index_usize reshare.COINS 0#usize
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          moulin_core.field.Fp) v3 { «end» := i3 }
      let v4 ←
        alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s8
      let s9 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
      let v5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
      let i4 ← Array.index_usize reshare.COINS 1#usize
      let s10 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          moulin_core.field.Fq) v5 { «end» := i4 }
      let v6 ←
        alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s10
      let s11 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
      ok ((s5, s7), (s9, s11))
  let c ← channel.Channel.erase_session_keys self.ch
  let s2 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 100#u8, 101#u8, 97#u8, 108#u8, 116#u8 ]))
  let s3 := alloc.vec.Vec.deref all
  let s4 := alloc.vec.Vec.deref all
  let s5 ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
  let f ←
    reshare.Reshare.echo { self with ch := c, held := p2, coins := p3 } s2 s3
      s4 s5
  let s6 ← channel.empty
  let p4 ← channel.single f s6
  ok (p4, { self with ch := c, held := p2, coins := p3 })

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::step]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.step
  (self : reshare.Reshare) (incoming : Slice Std.U8) :
  Result ((core.result.Result (Step (Option committee.Share)) Abort) ×
    reshare.Reshare)
  := do
  let (r, self1) ← reshare.Reshare.land self incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match self1.ch.round.val with
    | 2 =>
      let (r1, self2) ← reshare.Reshare.deal self1 val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (v, c) ← channel.Channel.send self2.ch val1
        ok (core.result.Result.Ok (Step.Send v), { self2 with ch := c })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Step (Option committee.Share)) (core.convert.FromSame Abort)
            residual
        ok (r2, self2)
    | 3 =>
      let (message, self2) ← reshare.Reshare.dealt self1 val
      let (v, c) ← channel.Channel.send self2.ch message
      ok (core.result.Result.Ok (Step.Send v), { self2 with ch := c })
    | 4 =>
      let (message, self2) ← reshare.Reshare.sum self1
      let (v, c) ← channel.Channel.send self2.ch message
      ok (core.result.Result.Ok (Step.Send v), { self2 with ch := c })
    | 5 =>
      let (message, self2) ← reshare.Reshare.coin self1 val
      let (v, c) ← channel.Channel.send self2.ch message
      ok (core.result.Result.Ok (Step.Send v), { self2 with ch := c })
    | 6 => reshare.Reshare.rows self1 val
    | 7 => reshare.Reshare.store self1 val
    | _ => ok (core.result.Result.Err Abort.OutOfTurn, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Step (Option committee.Share)) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [moulin_majority::reshare::leaves]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.leaves
  (step : core.result.Result (Step (Option committee.Share)) Abort) :
  Result Bool
  := do
  match step with
  | core.result.Result.Ok s =>
    match s with
    | Step.Send _ => ok false
    | Step.Done o _ => match o with
                       | none => ok true
                       | some _ => ok false
  | core.result.Result.Err _ => ok false

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::round]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.round
  (self : reshare.Reshare) (incoming : Slice Std.U8) :
  Result ((core.result.Result (Step (Option committee.Share)) Abort) ×
    reshare.Reshare)
  := do
  let (step, self1) ← reshare.Reshare.step self incoming
  let b ← reshare.leaves step
  if b
  then
    let s ← channel.empty
    ok (step, { self1 with ch := { self1.ch with pair_keys := s } })
  else ok (step, self1)

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::give]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.give
  (share : committee.Share) («to» : committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (seeds : Array (Array Std.U8 64#usize) 2#usize) :
  Result (core.result.Result (reshare.Reshare × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← committee.Committee.is_own share.public.committee
  let b1 ← if b
           then committee.Committee.is_own «to»
           else ok false
  let r ← require b1 Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← committee.Task.read_reshare task share.public «to»
    match o with
    | none => ok (core.result.Result.Err Abort.Task)
    | some task1 =>
      let keys ← prepare.placed share task1.group
      let a ← Array.index_usize seeds 0#usize
      let a1 ← Array.index_usize seeds 1#usize
      let r1 ←
        pairs.Greeting.start task1 share.public.committee «to» false kem_seed
          keys (Array.make 2#usize [ a, a1 ])
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (c, _, _) := val
        let i ← group.Group.point task1.group c.me
        let r2 ← require (i = share.index) Abort.Task
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (party, message) ←
            reshare.Reshare.new task1 share.public «to» val
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share.mod_p
          let s := alloc.vec.Vec.deref v
          let v1 ←
            alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone
              s
          let s1 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) share.mod_q
          let s2 := alloc.vec.Vec.deref v2
          let v3 ←
            alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone
              s2
          let s3 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v3
          ok (core.result.Result.Ok ({ party with held := (s1, s3) }, message))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::take]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.take
  («from» : committee.Shared) («to» : committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (seeds : Array (Array Std.U8 64#usize) 2#usize) :
  Result (core.result.Result (reshare.Reshare × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← committee.Committee.is_own «from».committee
  let b1 ← if b
           then committee.Committee.is_own «to»
           else ok false
  let r ← require b1 Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← committee.Task.read_reshare task «from» «to»
    match o with
    | none => ok (core.result.Result.Err Abort.Task)
    | some task1 =>
      let s ← channel.empty
      let a ← Array.index_usize seeds 0#usize
      let a1 ← Array.index_usize seeds 1#usize
      let r1 ←
        pairs.Greeting.start task1 «from».committee «to» true kem_seed s
          (Array.make 2#usize [ a, a1 ])
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let p ← reshare.Reshare.new task1 «from» «to» val
        ok (core.result.Result.Ok p)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [moulin_majority::reshare::{moulin_majority::reshare::Reshare}::confirm]:
    Source: 'moulin/majority/src/reshare.rs' -/
def _root_.moulin_majority.reshare.Reshare.confirm
  (self : reshare.Reshare) (incoming : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let r ← require (self.ch.round = 7#usize) Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, _) ← channel.Channel.take self.ch incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok ())
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

end moulin_majority
