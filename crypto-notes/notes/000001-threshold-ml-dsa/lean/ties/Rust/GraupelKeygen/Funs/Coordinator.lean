-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Early
import Rust.GraupelKeygen.Funs.Error
import Rust.GraupelKeygen.Funs.Lib
import Rust.GraupelKeygen.Funs.Rounds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Replies}::to]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Replies.to
  (self : coordinator.Replies) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.common
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.private place
  let i1 := alloc.vec.Vec.len v
  let i2 ← i + i1
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i2
  let s := alloc.vec.Vec.deref self.common
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.private place
  let s1 := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s1

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::open]: loop body 0:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.coordinator.Late.open_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some _ =>
    let points1 ← alloc.vec.Vec.push points (alloc.vec.Vec.new Std.U8)
    ok (cont (iter1, points1))

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::open]: loop 0:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel_keygen.coordinator.Late.open_loop0
  (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, points1) => coordinator.Late.open_loop0.body iter1 points1)
    (iter, points)

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::open]: loop body 1:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.coordinator.Late.open_loop1.body
  (round : Std.Usize) (threshold : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (taken : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done taken)
  | some place =>
    if round = rounds.UPLOAD
    then
      let taken1 ← alloc.vec.Vec.push taken (place >= threshold)
      ok (cont (iter1, taken1))
    else let taken1 ← alloc.vec.Vec.push taken false
         ok (cont (iter1, taken1))

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::open]: loop 1:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel_keygen.coordinator.Late.open_loop1
  (iter : core.ops.range.Range Std.Usize) (round : Std.Usize)
  (threshold : Std.Usize) (taken : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, taken1) => coordinator.Late.open_loop1.body round threshold
      iter1 taken1)
    (iter, taken)

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::open]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Late.open
  (round : Std.Usize) (threshold : Std.Usize) (parties : Std.Usize) :
  Result coordinator.Late
  := do
  let o ← rounds.of_uploaders round
  let uploads ←
    match o with
    | none => ok none
    | some field =>
      do
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ field ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let p ← rounds.first threshold
      let g ← moulin_mpc.gather.Gather.new ret p
      ok (some g)
  let points := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) threshold
  let taken := alloc.vec.Vec.with_capacity Bool parties
  let points1 ←
    coordinator.Late.open_loop0 { start := 0#usize, «end» := threshold } points
  let taken1 ←
    coordinator.Late.open_loop1 { start := 0#usize, «end» := parties } round
      threshold taken
  let v ← rounds.of_all round
  let p ← rounds.first parties
  let g ← moulin_mpc.gather.Gather.new v p
  ok { round, uploads, all := g, points := points1, taken := taken1 }

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::owing]: loop body 0:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.coordinator.Late.owing_loop.body
  (v : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (owing : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done owing)
  | some place =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v place
    if b
    then ok (cont (iter1, owing))
    else let owing1 ← alloc.vec.Vec.push owing place
         ok (cont (iter1, owing1))

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::owing]: loop 0:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel_keygen.coordinator.Late.owing_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (owing : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, owing1) => coordinator.Late.owing_loop.body v iter1 owing1)
    (iter, owing)

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::owing]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Late.owing
  (self : coordinator.Late) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.taken
  coordinator.Late.owing_loop { start := 0#usize, «end» := i } self.taken
    (alloc.vec.Vec.new Std.Usize)

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::upload_forms]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Late.upload_forms
  (self : coordinator.Late) (place : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let o ← rounds.of_uploaders self.round
  match o with
  | none => ok (alloc.vec.Vec.new moulin_core.pack.Vector)
  | some field =>
    let i := alloc.vec.Vec.len self.points
    if place < i
    then ok field.entry
    else ok (alloc.vec.Vec.new moulin_core.pack.Vector)

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::take_upload]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Late.take_upload
  (self : coordinator.Late) (place : Std.Usize) (own : Slice Std.U8)
  (points : Slice Std.U8) :
  Result ((core.result.Result Unit error.Abort) × coordinator.Late)
  := do
  let i := alloc.vec.Vec.len self.points
  if place >= i
  then ok (core.result.Result.Ok (), self)
  else
    match self.uploads with
    | none => ok (core.result.Result.Ok (), self)
    | some gather =>
      let (r, gather1) ← moulin_mpc.gather.Gather.take gather place own
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 points
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) self.points place
        let v1 := index_mut_back v
        ok (core.result.Result.Ok (),
          { self with uploads := (some gather1), points := v1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit error.Abort.Insts.CoreConvertFromAbort residual
        ok (r1, { self with uploads := (some gather1) })

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Late}::take]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Late.take
  (self : coordinator.Late) (place : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit error.Abort) × coordinator.Late)
  := do
  let threshold := alloc.vec.Vec.len self.points
  let parties := alloc.vec.Vec.len self.taken
  let a ←
    core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort
      moulin_mpc.error.Abort.Message
  let b : Bool ←
    if place < parties
    then
      do
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
          self.taken place
      ok (¬ b1)
    else ok false
  let r ← error.check a b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let forms ← coordinator.Late.upload_forms self place
    let s := alloc.vec.Vec.deref forms
    let own ← moulin_core.pack.len s
    let points ←
      if self.round = rounds.UPLOAD
      then do
           let i ← parties - threshold
           let i1 ← rounds.POINT_BYTES
           i1 * i
      else ok 0#usize
    let a1 ←
      core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort
        moulin_mpc.error.Abort.Message
    let i ← own + points
    let i1 := Slice.len message
    let b1 : Bool ←
      if i <= i1
      then
        do
        let s1 := alloc.vec.Vec.deref forms
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
            { «end» := own }
        moulin_core.pack.fits s1 s2
      else ok false
    let r1 ← error.check a1 b1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 := Slice.len message
      let «end» ← i2 - points
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
          { start := own, «end» }
      let (r2, g) ← moulin_mpc.gather.Gather.take self.all place s1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
            { «end» := own }
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
            { start := «end» }
        let (r3, self1) ←
          coordinator.Late.take_upload { self with all := g } place s2 s3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Bool) self1.taken place
          let v := index_mut_back true
          ok (core.result.Result.Ok (), { self1 with taken := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame error.Abort) residual
          ok (r4, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit error.Abort.Insts.CoreConvertFromAbort residual
        ok (r3, { self with all := g })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [graupel_keygen::coordinator::hand_one]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.hand_one
  (points : Slice Std.U8) (k : Std.Usize) (travels : Bool)
  («private» : alloc.vec.Vec Std.U8) :
  Result (Std.Usize × (alloc.vec.Vec Std.U8))
  := do
  if travels
  then
    let i ← rounds.POINT_BYTES
    let i1 ← i * k
    let i2 ← k + 1#usize
    let i3 ← rounds.POINT_BYTES
    let i4 ← i3 * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) points { start := i1, «end» := i4 }
    let private1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «private» s
    let k1 ← k + 1#usize
    ok (k1, private1)
  else ok (k, «private»)

/-- [graupel_keygen::coordinator::hand]: loop body 1:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.coordinator.hand_loop0_loop0.body
  (points : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8)) × Std.Usize) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some «to» =>
    let i := Slice.len points
    let i1 := Slice.len «private»
    let travels ← rounds.travels «from» «to» i i1
    let v ← Slice.index_usize points «from»
    let s := alloc.vec.Vec.deref v
    let (v1, index_mut_back) ← Slice.index_mut_usize «private» «to»
    let (k1, v2) ← coordinator.hand_one s k travels v1
    let s1 := index_mut_back v2
    ok (cont (iter1, s1, k1))

/-- [graupel_keygen::coordinator::hand]: loop 1:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel_keygen.coordinator.hand_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (points : Slice (alloc.vec.Vec Std.U8))
  («private» : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (k : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1, k1) => coordinator.hand_loop0_loop0.body points
      «from» iter1 private1 k1)
    (iter, «private», k)

/-- [graupel_keygen::coordinator::hand]: loop body 0:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.coordinator.hand_loop0.body
  (points : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some «from» =>
    let i := Slice.len «private»
    let private1 ←
      coordinator.hand_loop0_loop0 { start := 0#usize, «end» := i } points
        «private» «from» 0#usize
    ok (cont (iter1, private1))

/-- [graupel_keygen::coordinator::hand]: loop 0:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel_keygen.coordinator.hand_loop0
  (iter : core.ops.range.Range Std.Usize)
  (points : Slice (alloc.vec.Vec Std.U8))
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => coordinator.hand_loop0.body points iter1
      private1)
    (iter, «private»)

/-- [graupel_keygen::coordinator::hand]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.hand
  (points : Slice (alloc.vec.Vec Std.U8))
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len points
  coordinator.hand_loop0 { start := 0#usize, «end» := i } points «private»

/-- [graupel_keygen::coordinator::summed]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.summed
  (uploads : Option moulin_mpc.gather.Gather) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match uploads with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some gather =>
    let (l, _) ←
      moulin_mpc.gather.Gather.close gather (alloc.vec.Vec.new (alloc.vec.Vec
        moulin_core.field.Fp))
    let s ← moulin_mpc.channel.Landed.all_common l
    alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Coordinator<E>}::start]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Coordinator.start
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (committee : graupel_reshare.Committee) :
  Result (core.result.Result ((coordinator.Coordinator E) × (alloc.vec.Vec
    Std.U8)) error.Abort)
  := do
  let b ← valid committee
  let r ← error.check error.Abort.Committee b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let task ← early.task_of committee
    let bytes ← moulin_mpc.task.Task.write task
    let c ← moulin_mpc.channel.Channel.coordinator task 0#usize none
    let c1 ← moulin_mpc.coins.Coins.none
    let a := Array.repeat 64#usize 0#u8
    let early1 ← early.Early.new moulin_mpcengineEngineInst c committee c1 a
    let v ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
    let r1 ← moulin_mpc.channel.Round.silent v
    let c2 ←
      moulin_mpc.session.Coordinator.begin
        (early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple
        moulin_mpcengineEngineInst) early1 r1
    let threshold ← lift (UScalar.cast .Usize committee.threshold)
    let parties := alloc.vec.Vec.len committee.keys
    ok (core.result.Result.Ok
      ({ threshold, parties, early := (some c2), late := none }, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((coordinator.Coordinator E) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame error.Abort) residual

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Coordinator<E>}::owing]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Coordinator.owing
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : coordinator.Coordinator E) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  match self.early with
  | none =>
    match self.late with
    | none => ok (alloc.vec.Vec.new Std.Usize)
    | some late1 => coordinator.Late.owing late1
  | some early1 =>
    moulin_mpc.session.Coordinator.owing
      (early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple
      moulin_mpcengineEngineInst) early1

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Coordinator<E>}::take]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Coordinator.take
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : coordinator.Coordinator E) (place : Std.Usize)
  (message : Slice Std.U8) :
  Result ((core.result.Result Unit error.Abort) × (coordinator.Coordinator E))
  := do
  match self.early with
  | none =>
    match self.late with
    | none =>
      let a ←
        core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort
          moulin_mpc.error.Abort.OutOfTurn
      ok (core.result.Result.Err a, self)
    | some late1 =>
      let (r, late2) ← coordinator.Late.take late1 place message
      ok (r, { self with late := (some late2) })
  | some early1 =>
    let (r, early2) ←
      moulin_mpc.session.Coordinator.take
        (early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple
        moulin_mpcengineEngineInst) early1 place message
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), { self with early := (some early2) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit error.Abort.Insts.CoreConvertFromAbort residual
      ok (r1, { self with early := (some early2) })

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Coordinator<E>}::close]: loop body 0:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.coordinator.Coordinator.close_loop.body
  (r : moulin_mpc.session.Replies) (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some place =>
    let s ← moulin_mpc.session.Replies.impl.private r place
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let private1 ← alloc.vec.Vec.push «private» v
    ok (cont (iter1, private1))

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Coordinator<E>}::close]: loop 0:
    Source: 'graupel/keygen/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel_keygen.coordinator.Coordinator.close_loop
  (iter : core.ops.range.Range Std.Usize) (r : moulin_mpc.session.Replies)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => coordinator.Coordinator.close_loop.body r iter1
      private1)
    (iter, «private»)

/-- [graupel_keygen::coordinator::{graupel_keygen::coordinator::Coordinator<E>}::close]:
    Source: 'graupel/keygen/src/coordinator.rs' -/
def _root_.graupel_keygen.coordinator.Coordinator.close
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : coordinator.Coordinator E) (crs : moulin_mpc.crs.Crs) :
  Result ((core.result.Result coordinator.Replies error.Abort) ×
    (coordinator.Coordinator E))
  := do
  let a ←
    core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort
      moulin_mpc.error.Abort.OutOfTurn
  let v ← coordinator.Coordinator.owing moulin_mpcengineEngineInst self
  let b ← alloc.vec.Vec.is_empty Global v
  let r ← error.check a b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self.early with
    | none =>
      let (o, o1) := core.option.Option.take self.late
      let r1 ← moulin_mpc.error.due o
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let common ← coordinator.summed val.uploads
        let (landed, «private») ←
          moulin_mpc.gather.Gather.close val.all (alloc.vec.Vec.new
            (alloc.vec.Vec moulin_core.field.Fp))
        let s ← moulin_mpc.channel.Landed.all_common landed
        let common1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s
        let private1 ←
          if val.round = rounds.UPLOAD
          then
            do
            let s1 := alloc.vec.Vec.deref val.points
            let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «private»)
            let s3 ← coordinator.hand s1 s2
            ok (deref_mut_back s3)
          else ok «private»
        let o2 ←
          if val.round < rounds.STORE
          then
            do
            let i ← val.round + 1#usize
            let l ← coordinator.Late.open i self.threshold self.parties
            ok (some l)
          else ok o1
        ok (core.result.Result.Ok
          {
            common := common1,
            «private» := private1,
            last := (val.round = rounds.STORE)
          }, { self with late := o2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Replies error.Abort.Insts.CoreConvertFromAbort residual
        ok (r2, { self with late := o1 })
    | some early1 =>
      let (r1, early2) ←
        moulin_mpc.session.Coordinator.close
          (early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple
          moulin_mpcengineEngineInst) early1 crs
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b1 := core.option.Option.is_some val.done
        let (o, o1) ←
          if b1
          then
            do
            let l ←
              coordinator.Late.open rounds.MASK self.threshold self.parties
            ok (none, some l)
          else ok (some early2, self.late)
        let «private» :=
          alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) self.parties
        let private1 ←
          coordinator.Coordinator.close_loop
            { start := 0#usize, «end» := self.parties } val.replies «private»
        let s ← moulin_mpc.session.Replies.impl.common val.replies 0#usize
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        ok (core.result.Result.Ok
          { common := v1, «private» := private1, last := false },
          { self with early := o, late := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Replies error.Abort.Insts.CoreConvertFromAbort residual
        ok (r2, { self with early := (some early2) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Replies (core.convert.FromSame error.Abort) residual
    ok (r1, self)

end graupel_keygen
