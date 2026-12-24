-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Early
import Rust.GraupelKeygen.Funs.Error
import Rust.GraupelKeygen.Funs.Late
import Rust.GraupelKeygen.Funs.Lib
import Rust.GraupelKeygen.Funs.Upload
import Rust.GraupelKeygen.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::party::STACK]
    Source: 'graupel/keygen/src/party.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.party.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [graupel_keygen::party::{graupel_keygen::party::Party<E>}::start]:
    Source: 'graupel/keygen/src/party.rs' -/
def _root_.graupel_keygen.party.Party.start
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (identity : party.Identity)
  (committee : graupel_reshare.Committee)
  (standing : Slice (Array Std.U8 129#usize)) (task : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((party.Party E) × (alloc.vec.Vec Std.U8))
    error.Abort)
  := do
  let b ← valid committee
  let r ← error.check error.Abort.Committee b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) identity.kem_seed
    let own ← graupel_reshare.kem_public_key a
    let s := alloc.vec.Vec.deref committee.keys
    let s1 := alloc.vec.Vec.deref own
    let place ← place_of s s1
    let i := alloc.vec.Vec.len committee.keys
    let r1 ← error.check error.Abort.Committee (place < i)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let due ← early.task_of committee
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) identity.lasting
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let coins ← moulin_mpc.coins.Coins.new s2 fresh
      let i1 ← lift (UScalar.cast .U8 place)
      let i2 ← i1 + 1#u8
      let b1 ← graupel_reshare.place_taken standing due.committee i2
      let r2 ← error.check error.Abort.Committee (¬ b1)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ← moulin_mpc.task.Task.is due task
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
          let v1 ← moulin_mpc.coins.Coins.nonce coins due
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array
              (alloc.vec.Vec Std.U8) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let first ← moulin_mpc.channel.Round.new v ret
          let i3 := alloc.vec.Vec.len committee.keys
          let i4 ← moulin_mpc.channel.PAIR_KEY * i3
          let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
          let keys ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes) v2
          let c ← moulin_mpc.channel.Channel.party due 0#usize place keys none
          let a2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) identity.kem_seed
          let early1 ←
            early.Early.new moulin_mpcengineEngineInst c committee coins a2
          let a3 ←
            core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort
              moulin_mpc.error.Abort.Task
          let b2 ← early.Early.served_by moulin_mpcengineEngineInst early1 crs
          let r4 ← error.check a3 b2
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r5 ←
              moulin_mpc.session.Party.begin
                (early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple
                moulin_mpcengineEngineInst) early1 first
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (early2, message) := val
              let committee1 ←
                graupel_reshare.Committee.Insts.CoreCloneClone.clone committee
              let a4 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) identity.lasting
              let s3 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
              let lasting ← graupel.key.held 64#usize s3
              ok (core.result.Result.Ok
                ({
                   committee := committee1,
                   lasting,
                   trial := (some upload.TRIAL_BOUND),
                   early := (some early2),
                   late := none
                 }, message))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((party.Party E) × (alloc.vec.Vec Std.U8))
                error.Abort.Insts.CoreConvertFromAbort residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((party.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((party.Party E) × (alloc.vec.Vec Std.U8))
            error.Abort.Insts.CoreConvertFromAbort residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((party.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((party.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((party.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      error.Abort) residual

/-- [graupel_keygen::party::{graupel_keygen::party::Party<E>}::step]:
    Source: 'graupel/keygen/src/party.rs' -/
def _root_.graupel_keygen.party.Party.step
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : party.Party E) (crs : moulin_mpc.crs.Crs) (reply : Slice Std.U8) :
  Result ((core.result.Result late.Step error.Abort) × (party.Party E))
  := do
  let a := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice a)
  let z ← graupel.key.held 64#usize s
  let (lasting, z1) := core.mem.replace self.lasting z
  let (o, o1) := core.option.Option.take self.early
  match o with
  | none =>
    let (o2, o3) := core.option.Option.take self.late
    let r ← core.option.Option.ok_or o2 moulin_mpc.error.Abort.OutOfTurn
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← late.Late.impl.round val reply
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (late1, step) := val1
        ok (core.result.Result.Ok step,
          { self with lasting := z1, early := o1, late := late1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            late.Step (core.convert.FromSame error.Abort) residual
        ok (r2, { self with lasting := z1, early := o1, late := o3 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          late.Step error.Abort.Insts.CoreConvertFromAbort residual
      ok (r1, { self with lasting := z1, early := o1, late := o3 })
  | some early1 =>
    let (r, early2) ←
      moulin_mpc.session.Party.round
        (early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple
        moulin_mpcengineEngineInst) early1 crs reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | moulin_mpc.session.Step.Send message =>
        ok (core.result.Result.Ok (late.Step.Send message),
          { self with lasting, early := (some early2) })
      | moulin_mpc.session.Step.Listen =>
        let a1 ←
          core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort
            moulin_mpc.error.Abort.OutOfTurn
        ok (core.result.Result.Err a1,
          { self with lasting := z1, early := o1 })
      | moulin_mpc.session.Step.Store _ _ =>
        let a1 ←
          core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort
            moulin_mpc.error.Abort.OutOfTurn
        ok (core.result.Result.Err a1,
          { self with lasting := z1, early := o1 })
      | moulin_mpc.session.Step.Last _ =>
        let a1 ←
          core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort
            moulin_mpc.error.Abort.OutOfTurn
        ok (core.result.Result.Err a1,
          { self with lasting := z1, early := o1 })
      | moulin_mpc.session.Step.Done checked =>
        let c ←
          graupel_reshare.Committee.Insts.CoreCloneClone.clone self.committee
        let r1 ← late.Late.begin checked c lasting self.trial
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (late1, step) := val1
          ok (core.result.Result.Ok step,
            { self with lasting := z1, early := o1, late := (some late1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              late.Step (core.convert.FromSame error.Abort) residual
          ok (r2, { self with lasting := z1, early := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          late.Step error.Abort.Insts.CoreConvertFromAbort residual
      ok (r1, { self with lasting := z1, early := o1 })

/-- [graupel_keygen::party::{graupel_keygen::party::Party<E>}::round]:
    Source: 'graupel/keygen/src/party.rs' -/
def _root_.graupel_keygen.party.Party.round
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : party.Party E) (crs : moulin_mpc.crs.Crs) (reply : Slice Std.U8) :
  Result ((core.result.Result late.Step error.Abort) × (party.Party E))
  := do
  party.Party.step moulin_mpcengineEngineInst self crs reply

end graupel_keygen
