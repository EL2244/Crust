-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Channel
import Rust.MoulinMPC.Funs.Coins
import Rust.MoulinMPC.Funs.Commitment
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Mac
import Rust.MoulinMPC.Funs.Pads
import Rust.MoulinMPC.Funs.Rounds
import Rust.MoulinMPC.Funs.Wire
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::check::{moulin_mpc::check::MacCheck}::idle]:
    Source: 'moulin/mpc/src/check.rs' -/
def _root_.moulin_mpc.check.MacCheck.idle : Result check.MacCheck := do
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  ok { «open» := labels.Echo.Stored, opening := s, commitments := none }

/-- [moulin_mpc::check::{moulin_mpc::check::MacCheck}::commit]:
    Source: 'moulin/mpc/src/check.rs' -/
def _root_.moulin_mpc.check.MacCheck.commit
  (channel1 : channel.Channel) (coins1 : coins.Coins)
  (echoes : Array labels.Echo 2#usize)
  (sets : alloc.vec.Vec (mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))) :
  Result (core.result.Result (check.MacCheck × channel.Round) error.Abort)
  := do
  let e ← Array.index_usize echoes 0#usize
  let f ← rounds.check_commit e
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  if channel1.is_party
  then
    let share ← mac.check_share sets
    let (a, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 3#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) share
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice moulin_core.field.Fp)) a ()
    let s1 ← pads.pad_check channel1 s
    let a1 := index_mut_back s1
    let share1 := deref_mut_back a1
    let a2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 3#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) share1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice moulin_core.field.Fp)) a2 ()
    let v ←
      moulin_core.pack.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
    let value ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) value
    let s3 := alloc.vec.Vec.deref v1
    let r ← coins.Coins.impl.check coins1 channel1.digest s3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let e1 ← Array.index_usize echoes 1#usize
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) value
      let s4 := alloc.vec.Vec.deref v2
      let ((commitment1, opening), _) ← commitment.commit channel1 e1 s4 val
      let e2 ← Array.index_usize echoes 1#usize
      let y1 ←
        lift (Std.Array.to_slice (Array.make 1#usize [ commitment1 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret1 := alloc.slice.Slice.into_vec y1
      let r1 ← channel.Round.new ret ret1
      ok (core.result.Result.Ok
        ({ «open» := e2, opening, commitments := none }, r1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (check.MacCheck × channel.Round) (core.convert.FromSame error.Abort)
        residual
  else
    let e1 ← Array.index_usize echoes 1#usize
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
    let r ← channel.Round.silent ret
    ok (core.result.Result.Ok
      ({ «open» := e1, opening := s, commitments := none }, r))

/-- [moulin_mpc::check::{moulin_mpc::check::MacCheck}::open]:
    Source: 'moulin/mpc/src/check.rs' -/
def _root_.moulin_mpc.check.MacCheck.impl.open
  (self : check.MacCheck) (commitments : channel.Landed)
  (beside : Slice wire.Field) :
  Result (channel.Round × check.MacCheck)
  := do
  let f ← rounds.check_open self.open
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let ret1 ←
    alloc.vec.Vec.extend_from_slice wire.Field.Insts.CoreCloneClone ret beside
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.opening
  let s := alloc.vec.Vec.deref v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret2 := alloc.slice.Slice.into_vec y1
  let r ← channel.Round.with_first ret1 ret2
  ok (r, { self with commitments := (some commitments) })

/-- [moulin_mpc::check::{moulin_mpc::check::MacCheck}::settle]: loop body 0:
    Source: 'moulin/mpc/src/check.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.check.MacCheck.settle_loop0.body
  (e : labels.Echo) (p : parties.Parties) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (openings : channel.Landed)
  (commitments : channel.Landed) (iter : core.ops.range.Range Std.Usize)
  (opens : Bool) (shares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    moulin_core.field.Fp)) (Bool × (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (opens, shares))
  | some place =>
    let listed ← channel.Landed.entry commitments 0#usize place
    let opening ← channel.Landed.entry openings 0#usize place
    let (value, holds) ←
      commitment.open
        {
          parties := p,
          place := i,
          is_party := true,
          sid := a,
          digest := a1,
          crs_seed := o,
          keys := s,
          next := i1,
          task := o1,
          waiting := o2,
          own := v
        } place e listed opening rounds.CHECK_SHARE
    let b : Bool ←
      if holds
      then
        do
        let v1 ← moulin_core.pack.Vector.values mac.KEYS
        let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
        let s2 := alloc.vec.Vec.deref value
        moulin_core.pack.fits s1 s2
      else ok false
    let s1 := alloc.vec.Vec.deref value
    let shares1 ←
      moulin_core.pack.read_into
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1 shares
    ok (cont (iter1, opens && b, shares1))

/-- [moulin_mpc::check::{moulin_mpc::check::MacCheck}::settle]: loop 0:
    Source: 'moulin/mpc/src/check.rs' -/
@[rust_loop]
def _root_.moulin_mpc.check.MacCheck.settle_loop0
  (iter : core.ops.range.Range Std.Usize) (e : labels.Echo)
  (p : parties.Parties) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (openings : channel.Landed)
  (commitments : channel.Landed) (opens : Bool)
  (shares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (Bool × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, opens1, shares1) => check.MacCheck.settle_loop0.body e p i a
      a1 o s i1 o1 o2 v openings commitments iter1 opens1 shares1)
    (iter, opens, shares)

/-- [moulin_mpc::check::{moulin_mpc::check::MacCheck}::settle]: loop body 1:
    Source: 'moulin/mpc/src/check.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.check.MacCheck.settle_loop1.body
  (shares : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (total : Array moulin_core.field.Fp 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    moulin_core.field.Fp 3#usize)) (Array moulin_core.field.Fp 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some i =>
    let i1 ← i % mac.KEYS
    let f ← Array.index_usize total i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) shares i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let i2 ← i % mac.KEYS
    let a ← Array.update total i2 f2
    ok (cont (iter1, a))

/-- [moulin_mpc::check::{moulin_mpc::check::MacCheck}::settle]: loop 1:
    Source: 'moulin/mpc/src/check.rs' -/
@[rust_loop]
def _root_.moulin_mpc.check.MacCheck.settle_loop1
  (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec moulin_core.field.Fp)
  (total : Array moulin_core.field.Fp 3#usize) :
  Result (Array moulin_core.field.Fp 3#usize)
  := do
  loop
    (fun (iter1, total1) => check.MacCheck.settle_loop1.body shares iter1
      total1)
    (iter, total)

/-- [moulin_mpc::check::{moulin_mpc::check::MacCheck}::settle]:
    Source: 'moulin/mpc/src/check.rs' -/
def _root_.moulin_mpc.check.MacCheck.settle
  (self : check.MacCheck) (channel1 : channel.Channel)
  (openings : channel.Landed) :
  Result ((core.result.Result Unit error.Abort) × check.MacCheck)
  := do
  let (o, o1) := core.option.Option.take self.commitments
  let r ← error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if channel1.is_party
    then
      let i ← channel.Landed.senders openings 0#usize
      let (opens, shares) ←
        check.MacCheck.settle_loop0 { start := 0#usize, «end» := i } 
          self.open channel1.parties channel1.place channel1.sid
          channel1.digest channel1.crs_seed channel1.keys channel1.next
          channel1.task channel1.waiting channel1.own openings val true
          (alloc.vec.Vec.new moulin_core.field.Fp)
      let r1 ← error.check error.Abort.Opening opens
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let total := Array.repeat 3#usize moulin_core.field.Fp.ZERO
        let i1 := alloc.vec.Vec.len shares
        let total1 ←
          check.MacCheck.settle_loop1 { start := 0#usize, «end» := i1 } shares
            total
        let f ← Array.index_usize total1 0#usize
        let b ←
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f
            moulin_core.field.Fp.ZERO
        let b1 : Bool ←
          if b
          then
            do
            let f1 ← Array.index_usize total1 1#usize
            let b2 ←
              moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f1
                moulin_core.field.Fp.ZERO
            if b2
            then
              let f2 ← Array.index_usize total1 2#usize
              moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f2
                moulin_core.field.Fp.ZERO
            else ok false
          else ok false
        let r2 ← error.check error.Abort.MacCheck b1
        ok (r2, { self with commitments := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame error.Abort) residual
        ok (r2, { self with commitments := o1 })
    else ok (core.result.Result.Ok (), { self with commitments := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, { self with commitments := o1 })

end moulin_mpc
