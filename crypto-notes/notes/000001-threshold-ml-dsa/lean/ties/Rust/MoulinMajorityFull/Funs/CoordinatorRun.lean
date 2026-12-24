-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Batch
import Rust.MoulinMajorityFull.Funs.CoordinatorRelay
import Rust.MoulinMajorityFull.Funs.Dealt
import Rust.MoulinMajorityFull.Funs.EngineCheck
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.MoulinMajorityFull.Funs.Key
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Open
import Rust.MoulinMajorityFull.Funs.Params
import Rust.MoulinMajorityFull.Funs.Prep
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Funs.Resharing
import Rust.MoulinMajorityFull.Funs.Rounds
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Signing
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Coordinator
import Rust.MoulinMajorityFull.Types.CoordinatorRelay
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Pick
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Signing
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::engine::check::follow]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.follow
  (relay : coordinator.Relay) (program1 : program.Program) :
  Result ((core.result.Result Unit End) × coordinator.Relay)
  := do
  let products ← program.Program.closed program1
  core.mem.drop program1
  let counts ← engine.check.sums products
  let v ← engine.check.coins true
  let (r, relay1) ← coordinator.Relay.exchange relay v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← engine.check.first_coins val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← Array.index_usize counts 0#usize
      let v1 ← engine.check.summed i
      let (r2, relay2) ← coordinator.Relay.exchange relay1 v1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v2 ← engine.check.coins false
        let (r3, relay3) ← coordinator.Relay.exchange relay2 v2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r4 ← engine.check.coin val1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i1 ← Array.index_usize counts 1#usize
            let v3 ← engine.check.summed i1
            let (r5, relay4) ← coordinator.Relay.exchange relay3 v3
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let v4 ← engine.check.coins false
              let (r6, relay5) ← coordinator.Relay.exchange relay4 v4
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let r7 ← engine.check.last_coin val2 products
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let v5 ← engine.check.gate
                  let (r8, relay6) ← coordinator.Relay.exchange relay5 v5
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val3 =>
                    let r9 ← engine.check.test val3
                    ok (r9, relay6)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r9 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame End) residual
                    ok (r9, relay6)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame End) residual
                  ok (r8, relay5)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame End) residual
                ok (r7, relay5)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame End) residual
              ok (r6, relay4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame End) residual
            ok (r5, relay3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame End) residual
          ok (r4, relay3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame End) residual
        ok (r3, relay2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (r2, relay1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, relay1)

/-- [moulin_majority_full::batch::carry_on]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.carry_on
  (relay : coordinator.Relay) (task1 : task.Task)
  (committee : key_share.Committee) (key1 : fips.PublicKey)
  (fresh : Array (Array Std.U8 64#usize) 2#usize) :
  Result ((core.result.Result coordinator.Finished End) × coordinator.Relay)
  := do
  let i ← key_share.Committee.params committee
  let o ← params.named i
  let r ← core.option.Option.ok_or o End.NoRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← lift (UScalar.cast .Usize task1.attempts)
    let v ← batch.first task1.kind i1
    let (r1, relay1) ← coordinator.Relay.open relay task1 v
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ←
        task.Kind.Insts.CoreCmpPartialEqKind.eq task1.kind task.Kind.Packed
      if b
      then
        let i2 ← lift (UScalar.cast .Usize task1.attempts)
        let (r2, relay2) ←
          packed.prepare.prepare_packed
            coordinator.Relay.Insts.Moulin_majority_fullBatchPreparing
            fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages relay1
            i2 val (some { fresh, first := val1 }) (some key1)
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r3, relay3) ← coordinator.Relay.commit relay2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fp.Insts.ZeroizeDefaultIsZeroes)
            let s1 ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fq.Insts.ZeroizeDefaultIsZeroes)
            let (r4, relay4) ←
              batch.load coordinator.Relay.Insts.Moulin_majority_fullOpenOpener
                relay3 key1 val s s1 val2
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              ok (core.result.Result.Ok (coordinator.Finished.Batch relay4.rid
                relay4.digest val3), relay4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  coordinator.Finished (core.convert.FromSame End) residual
              ok (r5, relay4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                coordinator.Finished (core.convert.FromSame End) residual
            ok (r4, relay3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              coordinator.Finished (core.convert.FromSame End) residual
          ok (r3, relay2)
      else
        let i2 ← lift (UScalar.cast .Usize task1.attempts)
        let (r2, relay2) ←
          batch.early
            coordinator.Relay.Insts.Moulin_majority_fullBatchPreparing relay1
            i2 val (some { fresh, first := val1 }) (some key1)
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (program1, _, outputs) := val2
          let (r3, relay3) ← engine.check.follow relay2 program1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r4, relay4) ← coordinator.Relay.commit relay3
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s ←
                secret.Secret.Insts.CoreDefaultDefault.default
                  (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
                  (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                  field.Fp.Insts.ZeroizeDefaultIsZeroes)
              let s1 ←
                secret.Secret.Insts.CoreDefaultDefault.default
                  (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
                  (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                  field.Fq.Insts.ZeroizeDefaultIsZeroes)
              let (r5, relay5) ←
                batch.load
                  coordinator.Relay.Insts.Moulin_majority_fullOpenOpener relay4
                  key1 val s s1 outputs
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                ok (core.result.Result.Ok (coordinator.Finished.Batch
                  relay5.rid relay5.digest val3), relay5)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    coordinator.Finished (core.convert.FromSame End) residual
                ok (r6, relay5)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  coordinator.Finished (core.convert.FromSame End) residual
              ok (r5, relay4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                coordinator.Finished (core.convert.FromSame End) residual
            ok (r4, relay3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              coordinator.Finished (core.convert.FromSame End) residual
          ok (r3, relay2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Finished (core.convert.FromSame End) residual
      ok (r2, relay1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Finished (core.convert.FromSame End) residual
    ok (r1, relay)

/-- [moulin_majority_full::signing::carry_on]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.carry_on_loop0.body
  (held : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let v ← Slice.index_usize held i
    let s := alloc.vec.Vec.deref v
    let v1 ← wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar s
    let s1 := alloc.vec.Vec.deref v1
    let rows1 ←
      alloc.vec.Vec.extend_from_slice field.Fq.Insts.CoreCloneClone rows s1
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::signing::carry_on]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.carry_on_loop0
  (iter : core.ops.range.Range Std.Usize) (held : Slice (alloc.vec.Vec Std.U8))
  (rows : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, rows1) => signing.carry_on_loop0.body held iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::signing::carry_on]: loop body 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.carry_on_loop1.body
  (entered : alloc.sync.Arc signing.Entered) (mu : Array Std.U8 64#usize)
  (accepted : alloc.vec.Vec (pick.Pick × signing.Attempt))
  (z : secret.Secret (alloc.vec.Vec field.Fq))
  (iter : core.ops.range.Range Std.Usize)
  (signatures : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signatures)
  | some i =>
    let i1 ← fips.LEN_L
    let i2 ← i1 * i
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) z
    let i3 := alloc.vec.Vec.len v
    if i2 < i3
    then
      let i4 ← i + 1#usize
      let i5 ← fips.LEN_L
      let i6 ← i5 * i4
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) z
      let i7 := alloc.vec.Vec.len v1
      let «end» ←
        if i6 < i7
        then do
             let i8 ← i + 1#usize
             let i9 ← fips.LEN_L
             i9 * i8
        else
          do
          let v2 ←
            secret.Secret.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
              field.Fq.Insts.ZeroizeDefaultIsZeroes) z
          ok (alloc.vec.Vec.len v2)
      let (pick1, own) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pick.Pick ×
          signing.Attempt)) accepted i
      let e ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global entered
      let s := alloc.vec.Vec.deref own.z
      let v2 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) z
      let i8 ← fips.LEN_L
      let i9 ← i8 * i
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          field.Fq) v2 { start := i9, «end» }
      let o1 ← signing.signature e.key mu pick1 s s1
      match o1 with
      | none => ok (cont (iter1, signatures))
      | some signature =>
        let signatures1 ← alloc.vec.Vec.push signatures signature
        ok (cont (iter1, signatures1))
    else ok (cont (iter1, signatures))

/-- [moulin_majority_full::signing::carry_on]: loop 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.carry_on_loop1
  (iter : core.ops.range.Range Std.Usize)
  (entered : alloc.sync.Arc signing.Entered) (mu : Array Std.U8 64#usize)
  (accepted : alloc.vec.Vec (pick.Pick × signing.Attempt))
  (z : secret.Secret (alloc.vec.Vec field.Fq))
  (signatures : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, signatures1) => signing.carry_on_loop1.body entered mu
      accepted z iter1 signatures1)
    (iter, signatures)

/-- [moulin_majority_full::signing::carry_on]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.carry_on
  (relay : coordinator.Relay) (signing1 : signing.Signing) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) End) ×
    coordinator.Relay)
  := do
  let entered ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone signing1.entered
  let (r, relay1) ←
    signing.run coordinator.Relay.Insts.Moulin_majority_fullOpenOpener relay
      signing1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val
    if b
    then
      ok (core.result.Result.Ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
        relay1)
    else
      let i := alloc.vec.Vec.len val
      let f ← signing.last i
      let v ← signing.one f
      let (r1, relay2) ← coordinator.Relay.last relay1 v
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let held ← link.received.Received.impl.held val1 0#usize
        let i1 := Slice.len held
        let rows ←
          signing.carry_on_loop0 { start := 0#usize, «end» := i1 } held
            (alloc.vec.Vec.new field.Fq)
        let s := alloc.vec.Vec.deref rows
        let (r2, relay3) ←
          open.fitted field.Fq.Insts.Moulin_majority_fullOpenOpens
            coordinator.Relay.Insts.Moulin_majority_fullOpenOpener relay2 s
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i2 := alloc.vec.Vec.len val
          let signatures ←
            signing.carry_on_loop1 { start := 0#usize, «end» := i2 } entered
              signing1.mu val val2 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          ok (core.result.Result.Ok signatures, relay3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              End) residual
          ok (r3, relay3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame End)
            residual
        ok (r2, relay2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame End)
        residual
    ok (r1, relay1)

/-- [moulin_majority_full::resharing::carry]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.carry
  (relay : coordinator.Relay) (task1 : task.Task) :
  Result ((core.result.Result coordinator.Finished End) × coordinator.Relay)
  := do
  let v ← resharing.first
  let (r, relay1) ← coordinator.Relay.open relay task1 v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let d ← resharing.deals
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global relay1.quorum
    let v1 ← dealt.Deals.fields d q
    let (r1, relay2) ← coordinator.Relay.exchange relay1 v1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v2 ← resharing.dealt
      let (r2, relay3) ← coordinator.Relay.exchange relay2 v2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s ←
          secret.Secret.Insts.CoreDefaultDefault.default
            (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes)
        let (r3, relay4) ←
          resharing.open
            coordinator.Relay.Insts.Moulin_majority_fullPrepRunning relay3
            (alloc.vec.Vec.new Std.U8) s
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r4, relay5) ←
            resharing.Opened.test
              coordinator.Relay.Insts.Moulin_majority_fullPrepRunning val
              relay4 (alloc.vec.Vec.new Std.U8)
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v3 ← resharing.stored
            let (r5, relay6) ← coordinator.Relay.exchange relay5 v3
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (coordinator.Finished.Key
                relay5.digest), relay6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  coordinator.Finished (core.convert.FromSame End) residual
              ok (r6, relay6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                coordinator.Finished (core.convert.FromSame End) residual
            ok (r5, relay5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              coordinator.Finished (core.convert.FromSame End) residual
          ok (r4, relay4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Finished (core.convert.FromSame End) residual
        ok (r3, relay3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Finished (core.convert.FromSame End) residual
      ok (r2, relay2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Finished (core.convert.FromSame End) residual
    ok (r1, relay1)

/-- [moulin_majority_full::key::carry]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.carry
  (relay : coordinator.Relay) (task1 : task.Task)
  (committee : key_share.Committee) :
  Result ((core.result.Result coordinator.Finished End) × coordinator.Relay)
  := do
  let i ← key_share.Committee.params committee
  let o ← params.named i
  let r ← core.option.Option.ok_or o End.NoRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← key.first
    let (r1, relay1) ← coordinator.Relay.open relay task1 v
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, relay2) ←
        prep.deal coordinator.Relay.Insts.Moulin_majority_fullPrepRunning
          relay1 dealt.Sizes.KEY (alloc.vec.Vec.new wire.Field)
          (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (_, program1, _) := val1
        let (r3, relay3, program2) ←
          key.run_on coordinator.Relay.Insts.Moulin_majority_fullPrepRunning
            relay2 program1 val
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r4, relay4) ← engine.check.follow relay3 program2
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r5, relay5) ← coordinator.Relay.commit relay4
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let (r6, relay6) ←
                key.open_key
                  coordinator.Relay.Insts.Moulin_majority_fullOpenOpener relay5
                  (alloc.vec.Vec.new Std.U8) none
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let v1 ← rounds.empty wire.Name.Stored
                let (r7, relay7) ← coordinator.Relay.exchange relay6 v1
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  ok (core.result.Result.Ok (coordinator.Finished.Key
                    relay6.digest), relay7)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      coordinator.Finished (core.convert.FromSame End) residual
                  ok (r8, relay7)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    coordinator.Finished (core.convert.FromSame End) residual
                ok (r7, relay6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  coordinator.Finished (core.convert.FromSame End) residual
              ok (r6, relay5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                coordinator.Finished (core.convert.FromSame End) residual
            ok (r5, relay4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              coordinator.Finished (core.convert.FromSame End) residual
          ok (r4, relay3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Finished (core.convert.FromSame End) residual
        ok (r3, relay2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Finished (core.convert.FromSame End) residual
      ok (r2, relay1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Finished (core.convert.FromSame End) residual
    ok (r1, relay)

/-- [moulin_majority_full::coordinator::carry]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.carry
  (relay : coordinator.Relay) (job : coordinator.Job) :
  Result ((core.result.Result coordinator.Finished End) × coordinator.Relay)
  := do
  match job with
  | coordinator.Job.Key task1 committee => key.carry relay task1 committee
  | coordinator.Job.Batch task1 committee key1 fresh =>
    batch.carry_on relay task1 committee key1 fresh
  | coordinator.Job.Resharing task1 => resharing.carry relay task1
  | coordinator.Job.Signing signing1 =>
    let (r, relay1) ← signing.carry_on relay signing1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (coordinator.Finished.Signing val), relay1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Finished (core.convert.FromSame End) residual
      ok (r1, relay1)

/-- [moulin_majority_full::coordinator::run]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.run
  (relay : coordinator.Relay) (job : coordinator.Job) :
  Result ((core.result.Result coordinator.Finished End) × coordinator.Relay)
  := do
  let (done1, relay1) ← coordinator.carry relay job
  let relay2 ← coordinator.Relay.leave relay1
  ok (done1, relay2)

end moulin_majority_full
