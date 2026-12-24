-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.AllocSrcVecMod
import Rust.Gyre.Funs.Band
import Rust.Gyre.Funs.Check
import Rust.Gyre.Funs.Circuit
import Rust.Gyre.Funs.CoreSrcArrayEquality
import Rust.Gyre.Funs.CoreSrcOption
import Rust.Gyre.Funs.CoreSrcSliceCmp
import Rust.Gyre.Funs.Deal
import Rust.Gyre.Funs.Field
import Rust.Gyre.Funs.Finish
import Rust.Gyre.Funs.Links
import Rust.Gyre.Funs.Message
import Rust.Gyre.Funs.Task
import Rust.Gyre.Funs.Wire
import Rust.Gyre.Funs.Work
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::online::approval_statement]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.approval_statement
  (record : Array Std.U8 64#usize) (key : finish.Key) (request : Slice Std.U8)
  :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice record)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← task.key_name key
  let s1 ← lift (Array.to_slice a)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let bytes2 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 request
  let s2 := alloc.vec.Vec.deref bytes2
  hash.digest message.OF_APPROVAL s2

/-- [gyre::online::is_request]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.is_request (bytes : Slice Std.U8) : Result Bool := do
  let i := Slice.len bytes
  if i >= 2#usize
  then
    let i1 ← Slice.index_usize bytes 0#usize
    if i1 = 0#u8
    then
      let i2 := Slice.len bytes
      let i3 ← i2 - 2#usize
      let i4 ← Slice.index_usize bytes 1#usize
      let i5 ← lift (UScalar.cast .Usize i4)
      ok (i3 >= i5)
    else ok false
  else ok false

/-- [gyre::online::approved_by]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.approved_by
  (task1 : task.Task) (body : Slice Std.U8) : Result (Option Std.Usize) := do
  let o ← core.option.Option.as_ref task1.sharing
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← task.Committee.parties task1.committee
    let s := alloc.vec.Vec.deref v
    let o1 ← wire.parties_at body 0#usize s
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := alloc.vec.Vec.len val1
      let i1 ← 1#usize + task.ID_SIG_BYTES
      let i2 ← i * i1
      let «end» ← 1#usize + i2
      let i3 := alloc.vec.Vec.len val1
      if i3 != task1.committee.t
      then ok none
      else
        let i4 := Slice.len body
        if i4 <= «end»
        then ok none
        else
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
              { start := «end» }
          let b ← online.is_request s1
          if b
          then
            let a ← task.Committee.name task1.committee
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
                { start := «end» }
            let what ← online.approval_statement a val.key s2
            let s3 := alloc.vec.Vec.deref val1
            let i5 := alloc.vec.Vec.len val1
            let i6 ← 1#usize + i5
            let b1 ←
              task.Committee.all_signed task1.committee s3 message.APPROVAL
                what body i6
            if b1
            then ok (some «end»)
            else ok none
          else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.Usize residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.Usize residual

/-- [gyre::online::mu_of]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.mu_of
  (key : finish.Key) (request : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  mldsa.hash.mu_internal key.stock.tr request

/-- [gyre::online::give_statement]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.give_statement
  (task1 : Array Std.U8 64#usize) (session : Array Std.U8 64#usize)
  (view : Array Std.U8 64#usize) (digests : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice task1)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice session)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let s2 ← lift (Array.to_slice view)
  let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s2
  let bytes3 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes2 digests
  let s3 := alloc.vec.Vec.deref bytes3
  hash.digest message.OF_GIVEN s3

/-- [gyre::online::first_cleared]: loop body 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.first_cleared_loop.body
  (doubts : Slice finish.Doubt) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (chosen : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done chosen)
  | some k =>
    let d ← Slice.index_usize doubts k
    let i ← finish.Doubt.opens d
    let «end» ← «at» + i
    let i1 := Slice.len doubts
    if chosen = i1
    then
      let d1 ← Slice.index_usize doubts k
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) opened
          { start := «at», «end» }
      let b ← finish.Doubt.accepts d1 s
      if b
      then ok (cont (iter1, k, «end»))
      else ok (cont (iter1, chosen, «end»))
    else ok (cont (iter1, chosen, «end»))

/-- [gyre::online::first_cleared]: loop 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.first_cleared_loop
  (iter : core.ops.range.Range Std.Usize) (doubts : Slice finish.Doubt)
  (opened : Slice Std.U32) (chosen : Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, chosen1, at1) => online.first_cleared_loop.body doubts opened
      iter1 chosen1 at1)
    (iter, chosen, «at»)

/-- [gyre::online::first_cleared]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.first_cleared
  (doubts : Slice finish.Doubt) (opened : Slice Std.U32) :
  Result Std.Usize
  := do
  let chosen := Slice.len doubts
  let i := Slice.len doubts
  online.first_cleared_loop { start := 0#usize, «end» := i } doubts opened
    chosen 0#usize

/-- [gyre::online::band_values]: loop body 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.band_values_loop.body
  (doubts : Slice finish.Doubt) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let d ← Slice.index_usize doubts k
    let i ← finish.Doubt.opens d
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [gyre::online::band_values]: loop 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.band_values_loop
  (iter : core.ops.range.Range Std.Usize) (doubts : Slice finish.Doubt)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => online.band_values_loop.body doubts iter1 count1)
    (iter, count)

/-- [gyre::online::band_values]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.band_values (doubts : Slice finish.Doubt) : Result Std.Usize := do
  let i := Slice.len doubts
  online.band_values_loop { start := 0#usize, «end» := i } doubts 0#usize

/-- [gyre::online::first_accepted]: loop body 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.first_accepted_loop.body
  (key : finish.Key) (challenges : Slice finish.Challenge)
  (opened : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (chosen : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done chosen)
  | some k =>
    let i ← finish.RESPONSE_VALUES
    let «at» ← k * i
    let i1 := Slice.len challenges
    if chosen = i1
    then
      let c ← Slice.index_usize challenges k
      let i2 ← finish.RESPONSE_VALUES
      let i3 ← «at» + i2
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) opened
          { start := «at», «end» := i3 }
      let b ← finish.accepts key c s
      if b
      then ok (cont (iter1, k))
      else ok (cont (iter1, chosen))
    else ok (cont (iter1, chosen))

/-- [gyre::online::first_accepted]: loop 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.first_accepted_loop
  (iter : core.ops.range.Range Std.Usize) (key : finish.Key)
  (challenges : Slice finish.Challenge) (opened : Slice Std.U32)
  (chosen : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, chosen1) => online.first_accepted_loop.body key challenges
      opened iter1 chosen1)
    (iter, chosen)

/-- [gyre::online::first_accepted]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.first_accepted
  (key : finish.Key) (challenges : Slice finish.Challenge)
  (opened : Slice Std.U32) :
  Result Std.Usize
  := do
  let chosen := Slice.len challenges
  let i := Slice.len challenges
  online.first_accepted_loop { start := 0#usize, «end» := i } key challenges
    opened chosen

/-- [gyre::member::frame]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.frame
  (delivery : Slice Std.U8) («at» : Std.Usize) :
  Result (Std.U32 × Std.Usize)
  := do
  let i := Slice.len delivery
  let i1 ← i - «at»
  if i1 < 9#usize
  then ok (0#u32, 0#usize)
  else
    let i2 ← Slice.index_usize delivery «at»
    let i3 ← «at» + 1#usize
    let i4 ← Slice.index_usize delivery i3
    let i5 ← «at» + 2#usize
    let i6 ← Slice.index_usize delivery i5
    let i7 ← «at» + 3#usize
    let i8 ← Slice.index_usize delivery i7
    let number ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i2, i4, i6, i8 ]))
    let i9 ← «at» + 4#usize
    let i10 ← Slice.index_usize delivery i9
    let i11 ← «at» + 5#usize
    let i12 ← Slice.index_usize delivery i11
    let i13 ← «at» + 6#usize
    let i14 ← Slice.index_usize delivery i13
    let i15 ← «at» + 7#usize
    let i16 ← Slice.index_usize delivery i15
    let i17 ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ i10, i12, i14, i16 ]))
    let len ← lift (UScalar.cast .Usize i17)
    let i18 := Slice.len delivery
    let i19 ← i18 - «at»
    let i20 ← i19 - 8#usize
    if len > i20
    then ok (0#u32, 0#usize)
    else ok (number, len)

/-- [gyre::member::{gyre::member::Member}::attest]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.attest
  (self : member.Member) (me : Option task.Identity) (body : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) message.Abort)
  := do
  let r ← core.option.Option.ok_or me message.Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len body
    if i != 65#usize
    then ok (core.result.Result.Err message.Abort.Malformed)
    else
      let i1 ← Slice.index_usize body 0#usize
      if i1 != message.ATTEST
      then ok (core.result.Result.Err message.Abort.Malformed)
      else
        let asked ← wire.digest_at body 1#usize
        let b ←
          core.cmp.PartialEq.ne.trait_default
            (core.option.Option.Insts.CoreCmpPartialEqOption
            (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8))
            self.stated (some asked)
        if b
        then
          let b1 ←
            core.cmp.PartialEq.ne.trait_default
              (core.option.Option.Insts.CoreCmpPartialEqOption
              (Array.Insts.CoreCmpPartialEqArray 64#usize
              core.cmp.PartialEqU8)) self.earlier (some asked)
          if b1
          then ok (core.result.Result.Err message.Abort.OutOfTurn)
          else
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ message.ATTESTED ]
                : Array Std.U8 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let v ←
              task.Identity.sign_under val message.STATEMENT asked self.hedge
            let s := alloc.vec.Vec.deref v
            let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
            ok (core.result.Result.Ok ret1)
        else
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ message.ATTESTED ] :
              Array Std.U8 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let v ←
            task.Identity.sign_under val message.STATEMENT asked self.hedge
          let s := alloc.vec.Vec.deref v
          let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
          ok (core.result.Result.Ok ret1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual

/-- [gyre::member::{impl core::cmp::PartialEq<gyre::member::Stage> for gyre::member::Stage}::eq]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : member.Stage) (other : member.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [gyre::online::takes_use]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.takes_use (stage : member.Stage) (kind : Std.U8) : Result Bool := do
  match kind with
  | 7#uscalar =>
    member.Stage.Insts.CoreCmpPartialEqStage.eq stage member.Stage.Locked
  | 10#uscalar =>
    member.Stage.Insts.CoreCmpPartialEqStage.eq stage member.Stage.Locked
  | 5#uscalar =>
    member.Stage.Insts.CoreCmpPartialEqStage.eq stage member.Stage.EchoedUse
  | 6#uscalar =>
    match stage with
    | member.Stage.Hello => ok false
    | member.Stage.Dealt => ok false
    | member.Stage.Objected => ok false
    | member.Stage.Products => ok false
    | member.Stage.Folding => ok false
    | member.Stage.Last => ok false
    | member.Stage.EchoedView => ok false
    | member.Stage.ShownEnds => ok false
    | member.Stage.Complained => ok false
    | member.Stage.Voted => ok false
    | member.Stage.Locked => ok false
    | member.Stage.EchoedUse => ok false
    | member.Stage.ShownFirst => ok true
    | member.Stage.ShownSecond => ok true
    | member.Stage.ShownThird => ok true
    | member.Stage.Finished => ok false
  | _ => ok false

/-- [gyre::online::{gyre::member::Member}::padded]: loop body 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.padded_loop0.body
  (self : member.Member) (iter : core.ops.range.Range Std.Usize)
  (share : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    (member.Member × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, share))
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) share
        c
    let v := self.key
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
    let i2 ← mldsa.ring.add i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        share c
    let v1 := index_mut_back i2
    ok (cont (iter1, v1))

/-- [gyre::online::{gyre::member::Member}::padded]: loop 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.padded_loop0
  (iter : core.ops.range.Range Std.Usize) (self : member.Member)
  (share : field.Shares) :
  Result (member.Member × field.Shares)
  := do
  loop
    (fun (iter1, share1) => online.Member.padded_loop0.body self iter1 share1)
    (iter, share)

/-- [gyre::online::{gyre::member::Member}::padded]: loop body 2:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.padded_loop1_loop0.body
  (power : Std.U32) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : field.Shares) (share : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares) (field.Shares × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, share))
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) share
        c
    let i1 ← j * circuit.N1
    let i2 ← i1 + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s i2
    let i4 ← mldsa.ring.mul power i3
    let i5 ← mldsa.ring.add i i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        share c
    let v := index_mut_back i5
    ok (cont (iter1, s, v))

/-- [gyre::online::{gyre::member::Member}::padded]: loop 2:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.padded_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (share : field.Shares) (power : Std.U32) (j : Std.Usize) :
  Result (field.Shares × field.Shares)
  := do
  loop
    (fun (iter1, s1, share1) => online.Member.padded_loop1_loop0.body power j
      iter1 s1 share1)
    (iter, s, share)

/-- [gyre::online::{gyre::member::Member}::padded]: loop body 1:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.padded_loop1.body
  (party : Std.U32) (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (share : field.Shares) (power : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares × Std.U32) field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done share)
  | some j =>
    let power1 ← mldsa.ring.mul power party
    let (s1, share1) ←
      online.Member.padded_loop1_loop0
        { start := 0#usize, «end» := circuit.N1 } s share power1 j
    ok (cont (iter1, s1, share1, power1))

/-- [gyre::online::{gyre::member::Member}::padded]: loop 1:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.padded_loop1
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares) (party : Std.U32)
  (share : field.Shares) (power : Std.U32) :
  Result field.Shares
  := do
  loop
    (fun (iter1, s1, share1, power1) => online.Member.padded_loop1.body party
      iter1 s1 share1 power1)
    (iter, s, share, power)

/-- [gyre::online::{gyre::member::Member}::padded]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.padded
  (self : member.Member) (party : Std.U32) (share : field.Shares) :
  Result field.Shares
  := do
  let (self1, share1) ←
    online.Member.padded_loop0 { start := 0#usize, «end» := circuit.N1 } self
      share
  let i ← task.Task.work_values self1.task
  let i1 ← i / circuit.N1
  online.Member.padded_loop1 { start := 0#usize, «end» := i1 } self1.fresh
    party share1 1#u32

/-- [gyre::online::{gyre::member::Member}::parcel]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.parcel
  (self : member.Member) (party : Std.U32) (key : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let o ← transport.link_to self.link key
  match o with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some p =>
    let (out, secret) := p
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) secret
    let s := alloc.vec.Vec.deref out
    let pad ←
      hash.give_pad a s self.shape.session self.view self.links.me party
    let s1 ← online.Member.padded self party pad
    let s2 := alloc.vec.Vec.deref s1
    wire.pack out s2 0#usize circuit.N1

/-- [gyre::online::{gyre::member::Member}::give]: loop body 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.give_loop.body
  (k : task.Kind) (c : task.Committee) (o : Option task.Sharing)
  (i : Std.Usize) (i1 : Std.Usize) (f : circuit.Form) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (s : member.Stage) (i4 : Std.U32) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (i5 : Std.U64) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 32#usize) (a8 : Array Std.U8 64#usize)
  (a9 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8) (s1 : deal.Shape)
  (o1 : Option deal.Dealing) (v3 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U8) (l : links.Links)
  (a10 : Array Std.U8 64#usize) (o2 : Option (Array Std.U8 64#usize))
  (o3 : Option (Array Std.U8 64#usize)) (i6 : Std.Usize) (s2 : field.Shares)
  (o4 : Option work.Work) (o5 : Option check.Check) (s3 : field.Shares)
  (v6 : alloc.vec.Vec circuit.Ready) (s4 : field.Shares) (s5 : field.Shares)
  (o6 : Option (Array Std.U8 64#usize)) (i7 : Std.Usize)
  (a11 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec finish.Challenge)
  (v8 : alloc.vec.Vec finish.Doubt) (a12 : Array Std.U8 32#usize)
  (o7 : Option task.Share) (v9 : alloc.vec.Vec Std.U8) (b : Bool) (b1 : Bool)
  (iter : core.ops.range.Range Std.Usize) (digests : alloc.vec.Vec Std.U8)
  (parcels : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o8, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o8 with
  | none => ok (done (digests, parcels))
  | some k1 =>
    let i8 ← lift (UScalar.cast .U32 k1)
    let i9 ← i8 + 1#u32
    let i10 ← lift (UScalar.cast .U32 k1)
    let i11 ← i10 + 1#u32
    let s6 ←
      task.Committee.link_key
        {
          f := i2,
          t := i3,
          label := a,
          origin := a1,
          parent := a2,
          keys := v,
          links := v1
        } i11
    let parcel ←
      online.Member.parcel
        {
          task :=
            {
              kind := k,
              committee := c,
              sharing := o,
              attempts := i,
              at_once := i1,
              form := f,
              target :=
                (some
                  {
                    f := i2,
                    t := i3,
                    label := a,
                    origin := a1,
                    parent := a2,
                    keys := v,
                    links := v1
                  })
            },
          task_name := a3,
          stage := s,
          seen := i4,
          batch_seed := a4,
          hedge_seed := a5,
          calls := i5,
          hedge := a6,
          seed := a7,
          spare_seed := a8,
          link := a9,
          hello := v2,
          shape := s1,
          dealing := o1,
          received := v3,
          missing := v4,
          waiting := v5,
          links := l,
          view := a10,
          stated := o2,
          earlier := o3,
          folds := i6,
          fresh := s2,
          work := o4,
          check := o5,
          «local» := s3,
          ready := v6,
          key := s4,
          key_hat := s5,
          approved := o6,
          first := i7,
          mu := a11,
          challenges := v7,
          doubts := v8,
          rho := a12,
          stored := o7,
          certificate := v9,
          last := b,
          failed := b1
        } i9 s6
    let s7 := alloc.vec.Vec.deref parcel
    let a13 ← hash.digest message.OF_GIFT s7
    let s8 ← lift (Array.to_slice a13)
    let digests1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s8
    let s9 := alloc.vec.Vec.deref parcel
    let parcels1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 parcels s9
    ok (cont (iter1, digests1, parcels1))

/-- [gyre::online::{gyre::member::Member}::give]: loop 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.give_loop
  (iter : core.ops.range.Range Std.Usize) (k : task.Kind) (c : task.Committee)
  (o : Option task.Sharing) (i : Std.Usize) (i1 : Std.Usize) (f : circuit.Form)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (s : member.Stage) (i4 : Std.U32) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (i5 : Std.U64) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 32#usize) (a8 : Array Std.U8 64#usize)
  (a9 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8) (s1 : deal.Shape)
  (o1 : Option deal.Dealing) (v3 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U8) (l : links.Links)
  (a10 : Array Std.U8 64#usize) (o2 : Option (Array Std.U8 64#usize))
  (o3 : Option (Array Std.U8 64#usize)) (i6 : Std.Usize) (s2 : field.Shares)
  (o4 : Option work.Work) (o5 : Option check.Check) (s3 : field.Shares)
  (v6 : alloc.vec.Vec circuit.Ready) (s4 : field.Shares) (s5 : field.Shares)
  (o6 : Option (Array Std.U8 64#usize)) (i7 : Std.Usize)
  (a11 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec finish.Challenge)
  (v8 : alloc.vec.Vec finish.Doubt) (a12 : Array Std.U8 32#usize)
  (o7 : Option task.Share) (v9 : alloc.vec.Vec Std.U8) (b : Bool) (b1 : Bool)
  (digests : alloc.vec.Vec Std.U8) (parcels : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, digests1, parcels1) => online.Member.give_loop.body k c o i i1
      f i2 i3 a a1 a2 v v1 a3 s i4 a4 a5 i5 a6 a7 a8 a9 v2 s1 o1 v3 v4 v5 l a10
      o2 o3 i6 s2 o4 o5 s3 v6 s4 s5 o6 i7 a11 v7 v8 a12 o7 v9 b b1 iter1
      digests1 parcels1)
    (iter, digests, parcels)

/-- [gyre::online::{gyre::member::Member}::give]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.give
  (self : member.Member) (me : task.Identity) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  match self.task.target with
  | none =>
    let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
    let what ←
      online.give_statement self.task_name self.shape.session self.view s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ message.GIVE ] : Array
        Std.U8 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s1 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s1
    let v ← task.Identity.sign_under me message.GIVEN what self.hedge
    let s2 := alloc.vec.Vec.deref v
    let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s2
    let s3 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
    let ret3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret2 s3
    let s4 ← field.Shares.zeros 0#usize
    let s5 ← field.Shares.zeros 0#usize
    let s6 ← field.Shares.zeros 0#usize
    let a ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) self.link
    ok (ret3,
      {
        self
          with
          stage := member.Stage.Finished,
          link := a,
          fresh := s4,
          key := s5,
          key_hat := s6
      })
  | some next =>
    let i := alloc.vec.Vec.len next.keys
    let (digests, parcels) ←
      online.Member.give_loop { start := 0#usize, «end» := i } self.task.kind
        self.task.committee self.task.sharing self.task.attempts
        self.task.at_once self.task.form next.f next.t next.label next.origin
        next.parent next.keys next.links self.task_name self.stage self.seen
        self.batch_seed self.hedge_seed self.calls self.hedge self.seed
        self.spare_seed self.link self.hello self.shape self.dealing
        self.received self.missing self.waiting self.links self.view
        self.stated self.earlier self.folds self.fresh self.work self.check
        self.local self.ready self.key self.key_hat self.approved self.first
        self.mu self.challenges self.doubts self.rho self.stored
        self.certificate self.last self.failed (alloc.vec.Vec.new Std.U8)
        (alloc.vec.Vec.new Std.U8)
    let s := alloc.vec.Vec.deref digests
    let what ←
      online.give_statement self.task_name self.shape.session self.view s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ message.GIVE ] : Array
        Std.U8 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s1 := alloc.vec.Vec.deref digests
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s1
    let v ← task.Identity.sign_under me message.GIVEN what self.hedge
    let s2 := alloc.vec.Vec.deref v
    let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s2
    let s3 := alloc.vec.Vec.deref parcels
    let ret3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret2 s3
    let s4 ← field.Shares.zeros 0#usize
    let s5 ← field.Shares.zeros 0#usize
    let s6 ← field.Shares.zeros 0#usize
    let a ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) self.link
    ok (ret3,
      {
        self
          with
          stage := member.Stage.Finished,
          link := a,
          fresh := s4,
          key := s5,
          key_hat := s6
      })

/-- [gyre::online::{gyre::member::Member}::set_end]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.set_end (self : member.Member) : Result Std.Usize := do
  let «end» ← self.first + self.task.at_once
  let i := alloc.vec.Vec.len self.ready
  if «end» < i
  then ok «end»
  else ok (alloc.vec.Vec.len self.ready)

/-- [gyre::member::{gyre::member::Member}::topic]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.topic
  (self : member.Member) (kind : Std.U8) : Result links.Topic := do
  if kind = message.ON_VOTE
  then
    let view := Array.repeat 64#usize 0#u8
    ok { kind, session := self.shape.session, view }
  else ok { kind, session := self.shape.session, view := self.view }

/-- [gyre::member::{gyre::member::Member}::vouch]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.vouch
  (self : member.Member) (out : alloc.vec.Vec Std.U8) (kind : Std.U8)
  (body : Array Std.U8 64#usize) :
  Result (member.Member × (alloc.vec.Vec Std.U8))
  := do
  let t ← member.Member.topic self kind
  let statement ← links.Topic.on t body
  let out1 ← links.Links.tags self.links out statement
  ok ({ self with stated := (some statement), earlier := self.stated }, out1)

/-- [gyre::member::{gyre::member::Member}::show]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.show
  (self : member.Member) (kind : Std.U8) (shares : field.Shares)
  (next : member.Stage) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let s := alloc.vec.Vec.deref shares
  ct.open_slice core.marker.CopyU32 s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ message.SHARES ] : Array
      Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s1 := alloc.vec.Vec.deref shares
  let i := alloc.vec.Vec.len shares
  let ret1 ← wire.pack ret s1 0#usize i
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      ret1 { start := 1#usize }
  let body ← hash.digest message.OF_BODY s2
  let (self1, ret2) ← member.Member.vouch self ret1 kind body
  ok (ret2, { self1 with stage := next, «local» := shares })

/-- [gyre::online::{gyre::member::Member}::show_digits]: loop body 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.show_digits_loop.body
  (v : alloc.vec.Vec circuit.Ready) (iter : core.ops.range.Range Std.Usize)
  (shares : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some a =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        v a
    let s ← finish.digits r
    let s1 := alloc.vec.Vec.deref s
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 shares s1
    ok (cont (iter1, v1))

/-- [gyre::online::{gyre::member::Member}::show_digits]: loop 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.show_digits_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Ready)
  (shares : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, shares1) => online.Member.show_digits_loop.body v iter1
      shares1)
    (iter, shares)

/-- [gyre::online::{gyre::member::Member}::show_digits]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.show_digits
  (self : member.Member) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let i ← self.task.at_once * finish.DIGIT_VALUES
  let shares ← field.Shares.with_room i
  let i1 ← online.Member.set_end self
  let shares1 ←
    online.Member.show_digits_loop { start := self.first, «end» := i1 }
      self.ready shares
  member.Member.show self message.ON_FIRST shares1 member.Stage.ShownFirst

/-- [gyre::online::{gyre::member::Member}::echoed_use]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.echoed_use
  (self : member.Member) (me : task.Identity) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let t ← member.Member.topic self message.ON_USE
  let b ← links.Links.quorum self.links self.task.committee body t
  if b
  then
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a ← hash.view self.view message.ECHOED s
    match self.task.kind with
    | task.Kind.Keygen =>
      let v := self.key
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U32) v { «end» := 16#usize }
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
      let (v2, self1) ←
        member.Member.show { self with view := a } message.ON_FIRST v1
          member.Stage.ShownFirst
      ok (core.result.Result.Ok v2, self1)
    | task.Kind.Sign =>
      let (v, self1) ← online.Member.show_digits { self with view := a }
      ok (core.result.Result.Ok v, self1)
    | task.Kind.Reshare =>
      let (v, self1) ← online.Member.give { self with view := a } me
      ok (core.result.Result.Ok v, self1)
  else ok (core.result.Result.Err message.Abort.TooFew, self)

/-- [gyre::member::{gyre::member::Member}::echo]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.echo
  (self : member.Member) (kind : Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ message.TAGS ] : Array
      Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a := Array.repeat 64#usize 0#u8
  let (self1, ret1) ← member.Member.vouch self ret kind a
  ok (ret1, self1)

/-- [gyre::online::{gyre::member::Member}::bind]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.bind
  (self : member.Member) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let o ← core.option.Option.as_ref self.task.sharing
  let r ← core.option.Option.ok_or o message.Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← online.mu_of val.key request
    let a1 ← hash.view self.view message.SIGN request
    let (v, self1) ←
      member.Member.echo
        { self with stage := member.Stage.EchoedUse, view := a1, mu := a }
        message.ON_USE
    ok (core.result.Result.Ok v, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
    ok (r1, self)

/-- [gyre::online::{gyre::member::Member}::asked_with_approvals]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.asked_with_approvals
  (self : member.Member) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let i := alloc.vec.Vec.len self.ready
  if self.first >= i
  then ok (core.result.Result.Err message.Abort.OutOfTurn, self)
  else
    let o ← online.approved_by self.task body
    let r ← core.option.Option.ok_or o message.Abort.NotApproved
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
          { start := val }
      online.Member.bind self s
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self)

/-- [gyre::online::{gyre::member::Member}::asked]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.asked
  (self : member.Member) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let i := alloc.vec.Vec.len self.ready
  if self.first >= i
  then ok (core.result.Result.Err message.Abort.OutOfTurn, self)
  else
    let a ← hash.digest message.OF_REQUEST body
    let b ←
      core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8))
        self.approved (some a)
    if b
    then ok (core.result.Result.Err message.Abort.NotApproved, self)
    else
      let (r, self1) ← online.Member.bind self body
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok val, { self1 with approved := none })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort)
            residual
        ok (r1, self1)

/-- [gyre::online::{gyre::member::Member}::share_of]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.share_of
  (self : member.Member) (sharing : task.Sharing) : Result task.Share := do
  let v := self.key
  let i ← 16#usize + circuit.N1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) v
      { start := 16#usize, «end» := i }
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.link
  let a ← task.Committee.name self.task.committee
  ok
    {
      sharing,
      committee := a,
      party := self.links.me,
      form := self.task.form,
      s1 := v1,
      link := z
    }

/-- [gyre::online::{gyre::member::Member}::keep]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.keep
  (self : member.Member) (me : task.Identity) (key : finish.Key) :
  Result member.Member
  := do
  let sharing ← task.Sharing.made self.shape.session self.view key
  let what ← task.Sharing.certificate sharing self.task_name
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ message.DONE ] : Array
      Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v ← task.Identity.sign_under me message.CERTIFICATE what self.hedge
  let s := alloc.vec.Vec.deref v
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let s1 ← online.Member.share_of { self with certificate := ret1 } sharing
  ok { self with stored := (some s1), certificate := ret1 }

/-- [gyre::online::{gyre::member::Member}::store]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.store
  (self : member.Member) (me : task.Identity) (t : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let o ← finish.Key.new self.rho t
  let self1 ←
    match o with
    | none => ok self
    | some key => online.Member.keep self me key
  let s ← field.Shares.zeros 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ message.DONE ] : Array
      Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok (ret, { self1 with stage := member.Stage.Finished, key := s })

/-- [gyre::online::{gyre::member::Member}::show_public]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.show_public
  (self : member.Member) (opened : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let a ← finish.seed_of opened
  let a1 ← mldsa.sample.expand_a mldsa.params.Set.MlDsa65 a
  let v := self.key
  let i ← 16#usize + circuit.N1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) v
      { start := 16#usize, «end» := i }
  let i1 ← 16#usize + circuit.N1
  let i2 ← 16#usize + circuit.N1
  let i3 ← i2 + circuit.N2
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) v
      { start := i1, «end» := i3 }
  let t ← finish.public_vector a1 s s1
  member.Member.show { self with rho := a } message.ON_SECOND t
    member.Stage.ShownSecond

/-- [gyre::online::{gyre::member::Member}::settle]: loop body 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.settle_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Ready) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    circuit.Ready)) (alloc.vec.Vec circuit.Ready))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        circuit.Ready) v a
    let r1 ← circuit.Ready.spend r
    let v1 := index_mut_back r1
    ok (cont (iter1, v1))

/-- [gyre::online::{gyre::member::Member}::settle]: loop 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.settle_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Ready) :
  Result (alloc.vec.Vec circuit.Ready)
  := do
  loop
    (fun (iter1, v1) => online.Member.settle_loop.body iter1 v1)
    (iter, v)

/-- [gyre::online::{gyre::member::Member}::settle]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.settle
  (self : member.Member) (opened : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let «end» ← online.Member.set_end self
  let wide ←
    circuit.Form.Insts.CoreCmpPartialEqForm.eq self.task.form circuit.Form.Wide
  let (o, wide1, chosen) ←
    match self.task.sharing with
    | none => ok (none, wide, «end»)
    | some sharing =>
      do
      let (s, i) ←
        if wide
        then
          do
          let s1 := alloc.vec.Vec.deref self.doubts
          let i1 ← online.first_cleared s1 opened
          let chosen1 ← self.first + i1
          ok (sharing, chosen1)
        else
          do
          let s1 := alloc.vec.Vec.deref self.challenges
          let i1 ← online.first_accepted sharing.key s1 opened
          let chosen1 ← self.first + i1
          ok (sharing, chosen1)
      ok (some s, wide, i)
  let (s, a, out) ←
    if chosen < «end»
    then
      do
      let out1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) message.MASK
      let out2 ←
        if wide1
        then
          do
          let r ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              circuit.Ready) self.ready chosen
          let v := r.m
          let s1 := alloc.vec.Vec.deref v
          wire.pack out1 s1 0#usize circuit.N1
        else
          do
          let r ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              circuit.Ready) self.ready chosen
          let s1 ← finish.mask r
          let s2 := alloc.vec.Vec.deref s1
          let i ← finish.MASK_VALUES
          wire.pack out1 s2 0#usize i
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let a1 ← hash.view self.view message.SIGNED s1
      ok (member.Stage.Locked, a1, out2)
    else ok (self.stage, self.view, alloc.vec.Vec.new Std.U8)
  let v ← online.Member.settle_loop { start := self.first, «end» } self.ready
  if chosen < «end»
  then
    ok (out,
      {
        self
          with
          task := { self.task with sharing := o },
          stage := s,
          view := a,
          ready := v,
          first := «end»
      })
  else
    let i := alloc.vec.Vec.len v
    if «end» < i
    then
      online.Member.show_digits
        {
          self
            with
            task := { self.task with sharing := o },
            stage := s,
            view := a,
            ready := v,
            first := «end»
        }
    else
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ message.DONE ] : Array
          Std.U8 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (ret,
        {
          self
            with
            task := { self.task with sharing := o },
            stage := member.Stage.Finished,
            view := a,
            ready := v,
            first := «end»
        })

/-- [gyre::online::{gyre::member::Member}::show_band]: loop body 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.show_band_loop0.body
  (v : alloc.vec.Vec circuit.Ready) (i : Std.Usize)
  (v1 : alloc.vec.Vec finish.Doubt) (iter : core.ops.range.Range Std.Usize)
  (shares : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some k =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice finish.Doubt)
        v1 k
    let i1 ← i + k
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        v i1
    let s ← finish.Doubt.masks d r
    let s1 := alloc.vec.Vec.deref s
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 shares s1
    ok (cont (iter1, v2))

/-- [gyre::online::{gyre::member::Member}::show_band]: loop 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.show_band_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Ready)
  (i : Std.Usize) (v1 : alloc.vec.Vec finish.Doubt) (shares : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, shares1) => online.Member.show_band_loop0.body v i v1 iter1
      shares1)
    (iter, shares)

/-- [gyre::online::{gyre::member::Member}::show_band]: loop body 1:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.show_band_loop1.body
  (sharing : task.Sharing) (v : alloc.vec.Vec circuit.Ready) (i : Std.Usize)
  (v1 : alloc.vec.Vec finish.Challenge) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v2 : alloc.vec.Vec finish.Doubt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    finish.Doubt)) (task.Sharing × (alloc.vec.Vec finish.Doubt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sharing, v2))
  | some k =>
    let i1 ← finish.RESPONSE_VALUES
    let i2 ← k * i1
    let i3 ← k + 1#usize
    let i4 ← finish.RESPONSE_VALUES
    let i5 ← i3 * i4
    let psi ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) opened { start := i2, «end» := i5 }
    let i6 ← i + k
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        v i6
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        finish.Challenge) v1 k
    let s := alloc.vec.Vec.deref r.d
    let d ← finish.Doubt.new sharing.key c s psi
    let v3 ← alloc.vec.Vec.push v2 d
    ok (cont (iter1, v3))

/-- [gyre::online::{gyre::member::Member}::show_band]: loop 1:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.show_band_loop1
  (iter : core.ops.range.Range Std.Usize) (sharing : task.Sharing)
  (v : alloc.vec.Vec circuit.Ready) (i : Std.Usize)
  (v1 : alloc.vec.Vec finish.Challenge) (v2 : alloc.vec.Vec finish.Doubt)
  (opened : Slice Std.U32) :
  Result (task.Sharing × (alloc.vec.Vec finish.Doubt))
  := do
  loop
    (fun (iter1, v3) => online.Member.show_band_loop1.body sharing v i v1
      opened iter1 v3)
    (iter, v2)

/-- [gyre::online::{gyre::member::Member}::show_band]: loop body 2:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.show_band_loop2.body
  (v : alloc.vec.Vec circuit.Ready) (i : Std.Usize)
  (v1 : alloc.vec.Vec finish.Doubt) (iter : core.ops.range.Range Std.Usize)
  (shares : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some k =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice finish.Doubt)
        v1 k
    let i1 ← i + k
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        v i1
    let s ← finish.Doubt.masks d r
    let s1 := alloc.vec.Vec.deref s
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 shares s1
    ok (cont (iter1, v2))

/-- [gyre::online::{gyre::member::Member}::show_band]: loop 2:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.show_band_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Ready)
  (i : Std.Usize) (v1 : alloc.vec.Vec finish.Doubt) (shares : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, shares1) => online.Member.show_band_loop2.body v i v1 iter1
      shares1)
    (iter, shares)

/-- [gyre::online::{gyre::member::Member}::show_band]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.show_band
  (self : member.Member) (opened : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  match self.task.sharing with
  | none =>
    let s := alloc.vec.Vec.deref (alloc.vec.Vec.new finish.Doubt)
    let i ← online.band_values s
    let shares ← field.Shares.with_room i
    let i1 := alloc.vec.Vec.len (alloc.vec.Vec.new finish.Doubt)
    let shares1 ←
      online.Member.show_band_loop0 { start := 0#usize, «end» := i1 }
        self.ready self.first (alloc.vec.Vec.new finish.Doubt) shares
    member.Member.show { self with doubts := (alloc.vec.Vec.new finish.Doubt) }
      message.ON_THIRD shares1 member.Stage.ShownThird
  | some sharing =>
    let i := alloc.vec.Vec.len self.challenges
    let (sharing1, v) ←
      online.Member.show_band_loop1 { start := 0#usize, «end» := i } sharing
        self.ready self.first self.challenges (alloc.vec.Vec.new finish.Doubt)
        opened
    let s := alloc.vec.Vec.deref v
    let i1 ← online.band_values s
    let shares ← field.Shares.with_room i1
    let i2 := alloc.vec.Vec.len v
    let shares1 ←
      online.Member.show_band_loop2 { start := 0#usize, «end» := i2 }
        self.ready self.first v shares
    member.Member.show
      {
        self
          with
          task := { self.task with sharing := (some sharing1) }, doubts := v
      } message.ON_THIRD shares1 member.Stage.ShownThird

/-- [gyre::online::{gyre::member::Member}::show_responses]: loop body 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop_body]
def _root_.gyre.online.Member.show_responses_loop.body
  (f : circuit.Form) (v : alloc.vec.Vec circuit.Ready) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (v1 : alloc.vec.Vec finish.Challenge) (shares : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    (alloc.vec.Vec finish.Challenge) × field.Shares) (field.Shares ×
    (alloc.vec.Vec finish.Challenge) × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, v1, shares))
  | some a1 =>
    let i1 ← a1 - i
    let «at» ← i1 * finish.DIGIT_VALUES
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        v a1
    let s1 := alloc.vec.Vec.deref r.d
    let i2 ← «at» + finish.DIGIT_VALUES
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) opened { start := «at», «end» := i2 }
    let challenge ← finish.challenge a s1 s2
    let s3 := alloc.vec.Vec.deref s
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        v a1
    let own ← finish.responses s3 r1 challenge
    let b ← circuit.Form.Insts.CoreCmpPartialEqForm.eq f circuit.Form.Wide
    let own1 ←
      if b
      then
        do
        let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut own)
        let r2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            circuit.Ready) v a1
        let v2 := r2.m
        let s5 := alloc.vec.Vec.deref v2
        let r3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            circuit.Ready) v a1
        let v3 := r3.m2
        let s6 := alloc.vec.Vec.deref v3
        let s7 ← band.masked s4 s5 s6
        let v4 := deref_mut_back s7
        ok v4
      else ok own
    let s4 := alloc.vec.Vec.deref own1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 shares s4
    let v3 ← alloc.vec.Vec.push v1 challenge
    ok (cont (iter1, s, v3, v2))

/-- [gyre::online::{gyre::member::Member}::show_responses]: loop 0:
    Source: 'gyre/src/online.rs' -/
@[rust_loop]
def _root_.gyre.online.Member.show_responses_loop
  (iter : core.ops.range.Range Std.Usize) (f : circuit.Form)
  (v : alloc.vec.Vec circuit.Ready) (s : field.Shares) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec finish.Challenge)
  (opened : Slice Std.U32) (shares : field.Shares) :
  Result (field.Shares × (alloc.vec.Vec finish.Challenge) × field.Shares)
  := do
  loop
    (fun (iter1, s1, v2, shares1) => online.Member.show_responses_loop.body f v
      i a opened iter1 s1 v2 shares1)
    (iter, s, v1, shares)

/-- [gyre::online::{gyre::member::Member}::show_responses]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.show_responses
  (self : member.Member) (opened : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let i ← finish.RESPONSE_VALUES
  let i1 ← self.task.at_once * i
  let shares ← field.Shares.with_room i1
  let i2 ←
    online.Member.set_end
      { self with challenges := (alloc.vec.Vec.new finish.Challenge) }
  let (s, v, shares1) ←
    online.Member.show_responses_loop { start := self.first, «end» := i2 }
      self.task.form self.ready self.key_hat self.first self.mu
      (alloc.vec.Vec.new finish.Challenge) opened shares
  member.Member.show { self with key_hat := s, challenges := v }
    message.ON_SECOND shares1 member.Stage.ShownSecond

/-- [gyre::member::{gyre::member::Member}::opened]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.opened
  (self : member.Member) (kind : Std.U8) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U32) message.Abort) ×
    member.Member)
  := do
  let t ← member.Member.topic self kind
  let v := self.local
  let s := alloc.vec.Vec.deref v
  let o ← links.Links.open self.links self.task.committee body t s
  let r ← core.option.Option.ok_or o message.Abort.TooFew
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let v1 ← wire.packed s1
    let s2 := alloc.vec.Vec.deref v1
    let a ← hash.view self.view message.OPENED s2
    ok (core.result.Result.Ok val, { self with view := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame message.Abort) residual
    ok (r1, self)

/-- [gyre::online::{gyre::member::Member}::opened_use]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.opened_use
  (self : member.Member) (me : task.Identity) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  match self.stage with
  | member.Stage.Hello =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.Dealt =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.Objected =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.Products =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.Folding =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.Last =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.EchoedView =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.ShownEnds =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.Complained =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.Voted =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.Locked =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.EchoedUse =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.ShownFirst =>
    let (r, self1) ← member.Member.opened self message.ON_FIRST body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        task.Kind.Insts.CoreCmpPartialEqKind.eq self1.task.kind task.Kind.Sign
      if b
      then
        let s := alloc.vec.Vec.deref val
        let (v, self2) ← online.Member.show_responses self1 s
        ok (core.result.Result.Ok v, self2)
      else
        let s := alloc.vec.Vec.deref val
        let (v, self2) ← online.Member.show_public self1 s
        ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.ShownSecond =>
    let (r, self1) ← member.Member.opened self message.ON_SECOND body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        core.cmp.PartialEq.ne.trait_default
          task.Kind.Insts.CoreCmpPartialEqKind self1.task.kind task.Kind.Sign
      if b
      then
        let s := alloc.vec.Vec.deref val
        let (v, self2) ← online.Member.store self1 me s
        ok (core.result.Result.Ok v, self2)
      else
        let b1 ←
          circuit.Form.Insts.CoreCmpPartialEqForm.eq self1.task.form
            circuit.Form.Wide
        if b1
        then
          let s := alloc.vec.Vec.deref val
          let (v, self2) ← online.Member.show_band self1 s
          ok (core.result.Result.Ok v, self2)
        else
          let s := alloc.vec.Vec.deref val
          let (v, self2) ← online.Member.settle self1 s
          ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.ShownThird =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)
  | member.Stage.Finished =>
    let (r, self1) ← member.Member.opened self message.ON_THIRD body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (v, self2) ← online.Member.settle self1 s
      ok (core.result.Result.Ok v, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self1)

/-- [gyre::online::{gyre::member::Member}::handle_use]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.handle_use
  (self : member.Member) (me : Option task.Identity) (kind : Std.U8)
  (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let r ← core.option.Option.ok_or me message.Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← online.takes_use self.stage kind
    if b
    then
      match kind with
      | 7#uscalar => online.Member.asked self body
      | 10#uscalar => online.Member.asked_with_approvals self body
      | 5#uscalar => online.Member.echoed_use self val body
      | _ => online.Member.opened_use self val body
    else ok (core.result.Result.Err message.Abort.OutOfTurn, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
    ok (r1, self)

/-- [gyre::member::takes]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.takes (stage : member.Stage) (kind : Std.U8) : Result Bool := do
  let multiplying : Bool ←
    match stage with
    | member.Stage.Hello => ok false
    | member.Stage.Dealt => ok false
    | member.Stage.Objected => ok false
    | member.Stage.Products => ok true
    | member.Stage.Folding => ok true
    | member.Stage.Last => ok true
    | member.Stage.EchoedView => ok false
    | member.Stage.ShownEnds => ok false
    | member.Stage.Complained => ok false
    | member.Stage.Voted => ok false
    | member.Stage.Locked => ok false
    | member.Stage.EchoedUse => ok false
    | member.Stage.ShownFirst => ok false
    | member.Stage.ShownSecond => ok false
    | member.Stage.ShownThird => ok false
    | member.Stage.Finished => ok false
  let (stage1, undecided) ←
    if multiplying
    then ok (stage, true)
    else
      do
      let b : Bool ←
        match stage with
        | member.Stage.Hello => ok false
        | member.Stage.Dealt => ok false
        | member.Stage.Objected => ok false
        | member.Stage.Products => ok false
        | member.Stage.Folding => ok false
        | member.Stage.Last => ok false
        | member.Stage.EchoedView => ok true
        | member.Stage.ShownEnds => ok true
        | member.Stage.Complained => ok false
        | member.Stage.Voted => ok false
        | member.Stage.Locked => ok false
        | member.Stage.EchoedUse => ok false
        | member.Stage.ShownFirst => ok false
        | member.Stage.ShownSecond => ok false
        | member.Stage.ShownThird => ok false
        | member.Stage.Finished => ok false
      ok (stage, b)
  match kind with
  | 1#uscalar =>
    member.Stage.Insts.CoreCmpPartialEqStage.eq stage1 member.Stage.Hello
  | 2#uscalar =>
    member.Stage.Insts.CoreCmpPartialEqStage.eq stage1 member.Stage.Dealt
  | 11#uscalar =>
    if undecided
    then ok true
    else
      match stage1 with
      | member.Stage.Hello => ok false
      | member.Stage.Dealt => ok false
      | member.Stage.Objected => ok true
      | member.Stage.Products => ok false
      | member.Stage.Folding => ok false
      | member.Stage.Last => ok false
      | member.Stage.EchoedView => ok false
      | member.Stage.ShownEnds => ok false
      | member.Stage.Complained => ok true
      | member.Stage.Voted => ok false
      | member.Stage.Locked => ok false
      | member.Stage.EchoedUse => ok false
      | member.Stage.ShownFirst => ok false
      | member.Stage.ShownSecond => ok false
      | member.Stage.ShownThird => ok false
      | member.Stage.Finished => ok false
  | 12#uscalar =>
    if undecided
    then ok true
    else
      match stage1 with
      | member.Stage.Hello => ok false
      | member.Stage.Dealt => ok false
      | member.Stage.Objected => ok true
      | member.Stage.Products => ok false
      | member.Stage.Folding => ok false
      | member.Stage.Last => ok false
      | member.Stage.EchoedView => ok false
      | member.Stage.ShownEnds => ok false
      | member.Stage.Complained => ok true
      | member.Stage.Voted => ok false
      | member.Stage.Locked => ok false
      | member.Stage.EchoedUse => ok false
      | member.Stage.ShownFirst => ok false
      | member.Stage.ShownSecond => ok false
      | member.Stage.ShownThird => ok false
      | member.Stage.Finished => ok false
  | 3#uscalar => ok multiplying
  | 4#uscalar => ok multiplying
  | 5#uscalar =>
    member.Stage.Insts.CoreCmpPartialEqStage.eq stage1 member.Stage.EchoedView
  | 6#uscalar =>
    member.Stage.Insts.CoreCmpPartialEqStage.eq stage1 member.Stage.ShownEnds
  | 8#uscalar =>
    if undecided
    then ok true
    else
      member.Stage.Insts.CoreCmpPartialEqStage.eq stage1
        member.Stage.Complained
  | 9#uscalar =>
    member.Stage.Insts.CoreCmpPartialEqStage.eq stage1 member.Stage.Voted
  | _ => ok false

/-- [gyre::member::{gyre::member::Member}::voted]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.voted
  (self : member.Member) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let t ← member.Member.topic self message.ON_VOTE
  let b ← links.Links.quorum self.links self.task.committee body t
  if b
  then
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ message.SEED ] : Array
        Std.U8 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.seed ()
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
    ok (core.result.Result.Ok ret1,
      { self with stage := member.Stage.Finished })
  else ok (core.result.Result.Err message.Abort.TooFew, self)

/-- [gyre::member::{gyre::member::Member}::lock]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.lock
  (self : member.Member) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.spare_seed
  let l ← links.Links.forget_pads self.links
  let s ← field.Shares.zeros 0#usize
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq self.task.kind task.Kind.Sign
  if b
  then
    let s1 ← field.Shares.zeros 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ message.DONE ] : Array
        Std.U8 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (ret,
      {
        self
          with
          stage := member.Stage.Locked,
          seed := a,
          spare_seed := a1,
          links := l,
          fresh := s1,
          check := none,
          «local» := s
      })
  else
    let b1 ←
      task.Kind.Insts.CoreCmpPartialEqKind.eq self.task.kind task.Kind.Keygen
    if b1
    then
      let v := self.key
      let b2 ← alloc.vec.Vec.is_empty Global v
      if b2
      then
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ message.DONE ] : Array
            Std.U8 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (ret,
          {
            self
              with
              stage := member.Stage.Finished,
              seed := a,
              spare_seed := a1,
              links := l,
              check := none,
              «local» := s
          })
      else
        member.Member.echo
          {
            self
              with
              stage := member.Stage.EchoedUse,
              seed := a,
              spare_seed := a1,
              links := l,
              check := none,
              «local» := s
          } message.ON_USE
    else
      member.Member.echo
        {
          self
            with
            stage := member.Stage.EchoedUse,
            seed := a,
            spare_seed := a1,
            links := l,
            check := none,
            «local» := s
        } message.ON_USE

/-- [gyre::member::{gyre::member::Member}::complain]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.complain
  (self : member.Member) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ message.COMPLAINT ] : Array
      Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok (ret, { self with stage := member.Stage.Complained })

/-- [gyre::member::{gyre::member::Member}::opened_ends]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.opened_ends
  (self : member.Member) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let (r, self1) ← member.Member.opened self message.ON_ENDS body
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let b ← check.ends_meet s
    if b
    then
      let (v, self2) ← member.Member.lock self1
      ok (core.result.Result.Ok v, self2)
    else
      let (v, self2) ← member.Member.complain self1
      ok (core.result.Result.Ok v, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
    ok (r1, self1)

/-- [gyre::member::{gyre::member::Member}::echoed_view]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.echoed_view
  (self : member.Member) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let t ← member.Member.topic self message.ON_VIEW
  let b ← links.Links.quorum self.links self.task.committee body t
  if b
  then
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a ← hash.view self.view message.ECHOED s
    let b1 ←
      task.Kind.Insts.CoreCmpPartialEqKind.eq self.task.kind task.Kind.Reshare
    if b1
    then
      let (v, self1) ← member.Member.lock { self with view := a }
      ok (core.result.Result.Ok v, self1)
    else
      let ends ← field.Shares.copy self.local
      let (v, self1) ←
        member.Member.show { self with view := a } message.ON_ENDS ends
          member.Stage.ShownEnds
      ok (core.result.Result.Ok v, self1)
  else ok (core.result.Result.Err message.Abort.TooFew, self)

/-- [gyre::member::{gyre::member::Member}::draw]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.draw
  (self : member.Member) :
  Result ((Array Std.U32 16#usize) × member.Member)
  := do
  let challenge ← hash.challenge self.view
  let s ← lift (Array.to_slice challenge)
  let v ← wire.packed s
  let s1 := alloc.vec.Vec.deref v
  let a ← hash.view self.view message.CHALLENGE s1
  ok (challenge, { self with view := a })

/-- [gyre::member::{gyre::member::Member}::products]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.products
  (self : member.Member) (opened : Slice Std.U32) : Result member.Member := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none => ok { self with work := o1 }
  | some work1 =>
    let work2 ← work.Work.take work1 self.task opened
    let i ← work.Work.impl.taken work2
    let i1 ← work.rounds self.task.kind
    if i < i1
    then
      let i2 ← work.Work.impl.live work2
      if i2 > 0#usize
      then
        let (s, work3) ← work.Work.ask work2
        ok { self with work := (some work3), «local» := s }
      else
        let v ← work.Work.ready work2
        let o2 ← work.Work.fresh_key work2
        let s ← match o2 with
                | none => ok self.key
                | some key => ok key
        let (a, self1) ←
          member.Member.draw { self with work := o1, ready := v, key := s }
        let check1 ← check.Check.new work2.claims a
        let v1 := self1.fresh
        let s1 := alloc.vec.Vec.deref v1
        let s2 ← check.Check.ask check1 s1 0#usize
        ok
          {
            self1
              with
              stage := member.Stage.Folding,
              check := (some check1),
              «local» := s2
          }
    else
      let v ← work.Work.ready work2
      let o2 ← work.Work.fresh_key work2
      let s ← match o2 with
              | none => ok self.key
              | some key => ok key
      let (a, self1) ←
        member.Member.draw { self with work := o1, ready := v, key := s }
      let check1 ← check.Check.new work2.claims a
      let v1 := self1.fresh
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← check.Check.ask check1 s1 0#usize
      ok
        {
          self1
            with
            stage := member.Stage.Folding,
            check := (some check1),
            «local» := s2
        }

/-- [gyre::member::{gyre::member::Member}::parts]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.parts
  (self : member.Member) (request : links.Request) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ message.PARTS ] : Array
      Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  if self.last
  then
    let v := self.local
    let s := alloc.vec.Vec.deref v
    links.Links.parts self.links ret s request self.shape.f self.view
  else ok ret

/-- [gyre::member::{gyre::member::Member}::after_sums]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.after_sums
  (self : member.Member) (check1 : check.Check) (opened : Slice Std.U32)
  (request : links.Request) (r : Array Std.U32 16#usize) :
  Result ((alloc.vec.Vec Std.U8) × member.Member × check.Check)
  := do
  let b ←
    member.Stage.Insts.CoreCmpPartialEqStage.eq self.stage member.Stage.Folding
  if b
  then
    let v := self.fresh
    let s := alloc.vec.Vec.deref v
    let i ← self.folds * check.FOLD_VALUES
    let check2 ← check.Check.fold check1 opened s i r
    let i1 ← self.folds + 1#usize
    let b1 ← check.Check.is_short check2
    let (s1, s2) ←
      if b1
      then
        do
        let s3 := alloc.vec.Vec.deref v
        let s4 ← check.Check.ask_last check2 s3
        ok (member.Stage.Last, s4)
      else
        do
        let s3 := alloc.vec.Vec.deref v
        let i2 ← i1 * check.FOLD_VALUES
        let s4 ← check.Check.ask check2 s3 i2
        ok (self.stage, s4)
    let v1 ←
      member.Member.parts { self with stage := s1, folds := i1, «local» := s2 }
        request
    ok (v1, { self with stage := s1, folds := i1, «local» := s2 }, check2)
  else
    let v := self.fresh
    let s := alloc.vec.Vec.deref v
    let o ← check.Check.ends check1 opened s r
    match o with
    | none =>
      let (v1, self1) ← member.Member.complain self
      ok (v1, self1, check1)
    | some ends =>
      let (v1, self1) ←
        member.Member.echo
          { self with stage := member.Stage.EchoedView, «local» := ends }
          message.ON_VIEW
      ok (v1, self1, check1)

/-- [gyre::member::{gyre::member::Member}::requested]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.requested
  (self : member.Member) (body : Slice Std.U8) («at» : Std.Usize) :
  Result (core.result.Result links.Request message.Abort)
  := do
  let s := alloc.vec.Vec.deref self.links.members
  let o ← links.Request.read body «at» s self.shape.f
  core.option.Option.ok_or o message.Abort.Malformed

/-- [gyre::member::{gyre::member::Member}::sums]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.sums
  (self : member.Member) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let v := self.local
  let n := alloc.vec.Vec.len v
  let o ← wire.unpack body 0#usize n
  let r ← core.option.Option.ok_or o message.Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← wire.packed_len n
    let r1 ← member.Member.requested self body i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 ← wire.packed_len n
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
          { «end» := i1 }
      let a ← hash.view self.view message.SUMS s
      let b ←
        member.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
          member.Stage.Products
      if b
      then
        let s1 := alloc.vec.Vec.deref val
        let self1 ← member.Member.products { self with view := a } s1
        let v1 ← member.Member.parts self1 val1
        ok (core.result.Result.Ok v1, self1)
      else
        let (r2, self1) ← member.Member.draw { self with view := a }
        let (o1, o2) := core.option.Option.take self1.check
        match o1 with
        | none =>
          ok (core.result.Result.Err message.Abort.OutOfTurn,
            { self1 with check := o2 })
        | some check1 =>
          let s1 := alloc.vec.Vec.deref val
          let (reply, self2, check2) ←
            member.Member.after_sums { self1 with check := o2 } check1 s1 val1
              r2
          ok (core.result.Result.Ok reply,
            { self2 with check := (some check2) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
    ok (r1, self)

/-- [gyre::member::{gyre::member::Member}::begin]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.begin
  (self : member.Member) (fresh : field.Shares) (attempts : Std.Usize)
  (request : links.Request) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let b ←
    task.Kind.Insts.CoreCmpPartialEqKind.eq self.task.kind task.Kind.Reshare
  if b
  then
    member.Member.echo { self with stage := member.Stage.EchoedView, fresh }
      message.ON_VIEW
  else
    let «at» ← task.Task.check_values self.task
    let s := alloc.vec.Vec.deref fresh
    let work1 ← work.Work.new self.task attempts s «at»
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) fresh { «end» := «at» }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    let (s2, work2) ← work.Work.ask work1
    let v1 ←
      member.Member.parts
        {
          self
            with
            stage := member.Stage.Products,
            fresh := v,
            work := (some work2),
            «local» := s2
        } request
    ok (v1,
      {
        self
          with
          stage := member.Stage.Products,
          fresh := v,
          work := (some work2),
          «local» := s2
      })

/-- [gyre::member::{gyre::member::Member}::points_from]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.points_from
  (self : member.Member) (k : Std.Usize) (dealer : Std.U32)
  (header : Slice Std.U8) (parcel : Slice Std.U8) :
  Result (Option field.Shares)
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.received k
  let «name» ← hash.key_name a self.shape.session dealer self.links.me
  let i ← transport.SEAL_BYTES
  let a1 ← wire.digest_at parcel i
  let b ← wire.same «name» a1
  if b
  then
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) self.received k
    deal.receive self.shape dealer self.links.me header parcel a2
  else ok none

/-- [gyre::member::{gyre::member::Member}::parcels]: loop body 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop_body]
def _root_.gyre.member.Member.parcels_loop.body
  (s : deal.Shape) (l : links.Links) (dealers : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done starts)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts k
    let i1 ← Slice.index_usize dealers k
    let i2 ← deal.Shape.parcel_len s i1 l.me
    let i3 ← i + i2
    let starts1 ← alloc.vec.Vec.push starts i3
    ok (cont (iter1, starts1))

/-- [gyre::member::{gyre::member::Member}::parcels]: loop 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop]
def _root_.gyre.member.Member.parcels_loop
  (iter : core.ops.range.Range Std.Usize) (s : deal.Shape) (l : links.Links)
  (dealers : Slice Std.U32) (starts : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, starts1) => member.Member.parcels_loop.body s l dealers iter1
      starts1)
    (iter, starts)

/-- [gyre::member::{gyre::member::Member}::parcels]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.parcels
  (self : member.Member) (dealers : Slice Std.U32) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len dealers
  let i1 ← deal.Shape.header_len self.shape
  let i2 ← 1#usize + i1
  let i3 ← i2 + task.ID_SIG_BYTES
  let i4 ← i * i3
  let i5 ← 1#usize + i4
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i5 ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i6 := Slice.len dealers
  member.Member.parcels_loop { start := 0#usize, «end» := i6 } self.shape
    self.links dealers ret

/-- [gyre::member::{gyre::member::Member}::test_points]: loop body 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop_body]
def _root_.gyre.member.Member.test_points_loop.body
  (t : task.Task) (a : Array Std.U8 64#usize) (s : member.Stage) (i : Std.U32)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (i1 : Std.U64)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (s1 : deal.Shape) (o : Option deal.Dealing)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U8) (party : Std.U32) (v4 : alloc.vec.Vec Std.U32)
  (a7 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v6 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 32#usize)) (a8 : Array Std.U8 64#usize)
  (o1 : Option (Array Std.U8 64#usize)) (o2 : Option (Array Std.U8 64#usize))
  (i2 : Std.Usize) (s2 : field.Shares) (o3 : Option work.Work)
  (o4 : Option check.Check) (s3 : field.Shares)
  (v8 : alloc.vec.Vec circuit.Ready) (s4 : field.Shares) (s5 : field.Shares)
  (o5 : Option (Array Std.U8 64#usize)) (i3 : Std.Usize)
  (a9 : Array Std.U8 64#usize) (v9 : alloc.vec.Vec finish.Challenge)
  (v10 : alloc.vec.Vec finish.Doubt) (a10 : Array Std.U8 32#usize)
  (o6 : Option task.Share) (v11 : alloc.vec.Vec Std.U8) (b : Bool) (b1 : Bool)
  (dealers : Slice Std.U32) (body : Slice Std.U8) (d : Std.Usize)
  (size : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (own : deal.Dealing)
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec field.Shares)
  (made : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Shares) × (alloc.vec.Vec (Array Std.U8 32#usize))) (deal.Shape ×
    (alloc.vec.Vec field.Shares) × (alloc.vec.Vec (Array Std.U8 32#usize))))
  := do
  let (o7, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o7 with
  | none => ok (done (s1, points, made))
  | some k =>
    let i4 ← 1#usize + d
    let i5 ← size + task.ID_SIG_BYTES
    let i6 ← k * i5
    let «at» ← i4 + i6
    let s6 := alloc.vec.Vec.deref s1.listed
    let i7 ← Slice.index_usize dealers k
    let i8 ← wire.place s6 i7
    let a11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) own.links i8
    let made1 ← alloc.vec.Vec.push made a11
    let i9 ← Slice.index_usize dealers k
    if i9 = party
    then
      let s7 ← field.Shares.copy own.own
      let points1 ← alloc.vec.Vec.push points s7
      ok (cont (iter1, points1, made1))
    else
      let i10 ← Slice.index_usize dealers k
      let i11 ← «at» + size
      let s7 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
          { start := «at», «end» := i11 }
      let i12 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          starts k
      let i13 ← k + 1#usize
      let i14 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          starts i13
      let s8 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
          { start := i12, «end» := i14 }
      let o8 ←
        member.Member.points_from
          {
            task := t,
            task_name := a,
            stage := s,
            seen := i,
            batch_seed := a1,
            hedge_seed := a2,
            calls := i1,
            hedge := a3,
            seed := a4,
            spare_seed := a5,
            link := a6,
            hello := v,
            shape := s1,
            dealing := o,
            received := v1,
            missing := v2,
            waiting := v3,
            links :=
              {
                me := party,
                members := v4,
                session := a7,
                pad := v5,
                sending := v6,
                checking := v7
              },
            view := a8,
            stated := o1,
            earlier := o2,
            folds := i2,
            fresh := s2,
            work := o3,
            check := o4,
            «local» := s3,
            ready := v8,
            key := s4,
            key_hat := s5,
            approved := o5,
            first := i3,
            mu := a9,
            challenges := v9,
            doubts := v10,
            rho := a10,
            stored := o6,
            certificate := v11,
            last := b,
            failed := b1
          } k i10 s7 s8
      match o8 with
      | none => ok (cont (iter1, points, made1))
      | some mine =>
        let points1 ← alloc.vec.Vec.push points mine
        ok (cont (iter1, points1, made1))

/-- [gyre::member::{gyre::member::Member}::test_points]: loop 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop]
def _root_.gyre.member.Member.test_points_loop
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (a : Array Std.U8 64#usize) (s : member.Stage) (i : Std.U32)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (i1 : Std.U64)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (s1 : deal.Shape) (o : Option deal.Dealing)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U8) (party : Std.U32) (v4 : alloc.vec.Vec Std.U32)
  (a7 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v6 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 32#usize)) (a8 : Array Std.U8 64#usize)
  (o1 : Option (Array Std.U8 64#usize)) (o2 : Option (Array Std.U8 64#usize))
  (i2 : Std.Usize) (s2 : field.Shares) (o3 : Option work.Work)
  (o4 : Option check.Check) (s3 : field.Shares)
  (v8 : alloc.vec.Vec circuit.Ready) (s4 : field.Shares) (s5 : field.Shares)
  (o5 : Option (Array Std.U8 64#usize)) (i3 : Std.Usize)
  (a9 : Array Std.U8 64#usize) (v9 : alloc.vec.Vec finish.Challenge)
  (v10 : alloc.vec.Vec finish.Doubt) (a10 : Array Std.U8 32#usize)
  (o6 : Option task.Share) (v11 : alloc.vec.Vec Std.U8) (b : Bool) (b1 : Bool)
  (dealers : Slice Std.U32) (body : Slice Std.U8) (d : Std.Usize)
  (size : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (own : deal.Dealing)
  (points : alloc.vec.Vec field.Shares)
  (made : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (deal.Shape × (alloc.vec.Vec field.Shares) × (alloc.vec.Vec (Array
    Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, points1, made1) => member.Member.test_points_loop.body t a s i
      a1 a2 i1 a3 a4 a5 a6 v s1 o v1 v2 v3 party v4 a7 v5 v6 v7 a8 o1 o2 i2 s2
      o3 o4 s3 v8 s4 s5 o5 i3 a9 v9 v10 a10 o6 v11 b b1 dealers body d size
      starts own iter1 points1 made1)
    (iter, points, made)

/-- [gyre::member::{gyre::member::Member}::test_points]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.test_points
  (self : member.Member) (dealers : Slice Std.U32) (body : Slice Std.U8)
  (request : links.Request) :
  Result ((alloc.vec.Vec Std.U8) × member.Member)
  := do
  let d := Slice.len dealers
  let size ← deal.Shape.header_len self.shape
  let starts ← member.Member.parcels self dealers
  let (o, o1) := core.option.Option.take self.dealing
  match o with
  | none => member.Member.complain { self with dealing := o1 }
  | some own =>
    let made := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) d
    let (s, points, made1) ←
      member.Member.test_points_loop { start := 0#usize, «end» := d } 
        self.task self.task_name self.stage self.seen self.batch_seed
        self.hedge_seed self.calls self.hedge self.seed self.spare_seed
        self.link self.hello self.shape o1 self.received self.missing
        self.waiting self.links.me self.links.members self.links.session
        self.links.pad self.links.sending self.links.checking self.view
        self.stated self.earlier self.folds self.fresh self.work self.check
        self.local self.ready self.key self.key_hat self.approved self.first
        self.mu self.challenges self.doubts self.rho self.stored
        self.certificate self.last self.failed dealers body d size starts own
        (alloc.vec.Vec.new field.Shares) made
    let s1 := alloc.vec.Vec.deref made1
    let s2 := alloc.vec.Vec.deref self.received
    let l ← links.Links.new s.session self.links.me dealers s1 s2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        made1
    let v ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        self.received
    let a ← task.Task.first_view self.task s.session body size
    let i := alloc.vec.Vec.len points
    if i < d
    then
      member.Member.complain
        {
          self
            with
            shape := s, dealing := o1, received := v, links := l, view := a
        }
    else
      if self.failed
      then
        member.Member.complain
          {
            self
              with
              shape := s, dealing := o1, received := v, links := l, view := a
          }
      else
        let i1 := alloc.vec.Vec.len s.listed
        let attempts ← task.Task.attempts_with self.task i1 d
        let s3 := alloc.vec.Vec.deref points
        let s4 ← deal.extract dealers s3 s.f s.len
        member.Member.begin
          {
            self
              with
              shape := s, dealing := o1, received := v, links := l, view := a
          } s4 attempts request

/-- Trait implementation: [gyre::member::{impl core::cmp::PartialEq<gyre::member::Stage> for gyre::member::Stage}]
    Source: 'gyre/src/member.rs' -/
@[reducible]
impl_def member.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq
  member.Stage member.Stage := {
  eq := member.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    member.Stage.Insts.CoreCmpPartialEqStage
}

/-- [gyre::member::{gyre::member::Member}::answered]: loop body 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop_body]
def _root_.gyre.member.Member.answered_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (l : links.Links) (body : Slice Std.U8) («from» : alloc.vec.Vec Std.U32)
  (dealers : alloc.vec.Vec Std.U32) (waiting : alloc.vec.Vec Std.U8)
  (starts : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize)) (b : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × Bool) ((alloc.vec.Vec (Array Std.U8 32#usize)) ×
    links.Links × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v3, l, b))
  | some j =>
    let s := alloc.vec.Vec.deref dealers
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        «from» j
    let k ← wire.place s i2
    let i3 := alloc.vec.Vec.len «from»
    let i4 ← 1#usize + i3
    let i5 ← transport.SEAL_BYTES
    let i6 ← j * i5
    let «at» ← i4 + i6
    let s1 := alloc.vec.Vec.deref waiting
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts k
    let i8 ← transport.SEAL_BYTES
    let i9 ← i7 + i8
    let «name» ← wire.digest_at s1 i9
    let i10 ← transport.SEAL_BYTES
    let i11 ← «at» + i10
    let «seal» ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := «at», «end» := i11 }
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        «from» j
    let o1 ←
      transport.unseal
        {
          session := a1,
          listed := v,
          spare := v1,
          objections := v2,
          f := i,
          len := i1
        } i12 l.me a «seal» «name»
    match o1 with
    | none => ok (cont (iter1, v3, true))
    | some key =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v3 k
      let v4 := index_mut_back key
      ok (cont (iter1, v4, b))

/-- [gyre::member::{gyre::member::Member}::answered]: loop 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop]
def _root_.gyre.member.Member.answered_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (v3 : alloc.vec.Vec (Array Std.U8 32#usize))
  (l : links.Links) (b : Bool) (body : Slice Std.U8)
  («from» : alloc.vec.Vec Std.U32) (dealers : alloc.vec.Vec Std.U32)
  (waiting : alloc.vec.Vec Std.U8) (starts : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × links.Links × Bool)
  := do
  loop
    (fun (iter1, v4, b1) => member.Member.answered_loop.body a a1 v v1 v2 i i1
      l body «from» dealers waiting starts iter1 v4 b1)
    (iter, v3, b)

/-- [gyre::member::{gyre::member::Member}::answered]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.answered
  (self : member.Member) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let s := alloc.vec.Vec.deref self.shape.listed
  let o ← wire.parties_at body 0#usize s
  let r ← core.option.Option.ok_or o message.Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let i1 ← transport.SEAL_BYTES
    let i2 ← 1#usize + i1
    let i3 ← i * i2
    let «end» ← 1#usize + i3
    let b ←
      member.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
        member.Stage.Complained
    if b
    then
      let (v, self1) ← member.Member.complain self
      ok (core.result.Result.Ok v, self1)
    else
      let b1 ←
        member.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
          member.Stage.EchoedView
      if b1
      then
        let (v, self1) ← member.Member.echo self message.ON_VIEW
        ok (core.result.Result.Ok v, self1)
      else
        let b2 ←
          member.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
            member.Stage.ShownEnds
        if b2
        then ok (core.result.Result.Err message.Abort.OutOfTurn, self)
        else
          let b3 ←
            core.cmp.PartialEq.ne.trait_default
              member.Stage.Insts.CoreCmpPartialEqStage self.stage
              member.Stage.Objected
          if b3
          then
            let r1 ← member.Member.requested self body «end»
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let v ← member.Member.parts self val1
              ok (core.result.Result.Ok v, self)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort)
                  residual
              ok (r2, self)
          else
            let s1 := alloc.vec.Vec.deref self.waiting
            let s2 := alloc.vec.Vec.deref self.shape.listed
            let o1 ← wire.parties_at s1 0#usize s2
            let r1 ← core.option.Option.ok_or o1 message.Abort.Malformed
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let s3 := alloc.vec.Vec.deref val1
              let o2 ← links.Request.read body «end» s3 self.shape.f
              let r2 ← core.option.Option.ok_or o2 message.Abort.Malformed
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let b4 ←
                  alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32
                    val self.missing
                if b4
                then ok (core.result.Result.Err message.Abort.Malformed, self)
                else
                  let (waiting, v) ←
                    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                      Std.U8) self.waiting
                  let s4 := alloc.vec.Vec.deref val1
                  let starts ←
                    member.Member.parcels { self with waiting := v } s4
                  let i4 := alloc.vec.Vec.len val
                  let (v1, l, b5) ←
                    member.Member.answered_loop
                      { start := 0#usize, «end» := i4 } self.spare_seed
                      self.shape.session self.shape.listed self.shape.spare
                      self.shape.objections self.shape.f self.shape.len
                      self.received self.links self.failed body val val1
                      waiting starts
                  let s5 := alloc.vec.Vec.deref val1
                  let s6 := alloc.vec.Vec.deref waiting
                  let (v2, self1) ←
                    member.Member.test_points
                      {
                        self
                          with
                          received := v1,
                          waiting := v,
                          links := l,
                          failed := b5
                      } s5 s6 val2
                  ok (core.result.Result.Ok v2, self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    message.Abort) residual
                ok (r3, self)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort)
                  residual
              ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
    ok (r1, self)

/-- [gyre::member::{gyre::member::Member}::answer]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.answer
  (self : member.Member) (body : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) message.Abort)
  := do
  let s := alloc.vec.Vec.deref self.shape.listed
  let o ← transport.objections_at self.task.committee s body 0#usize
  let r ← core.option.Option.ok_or o message.Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ message.ANSWER ] : Array
        Std.U8 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s1 := alloc.vec.Vec.deref val
    let ret1 ← transport.put_answers ret self.shape self.links.me self.seed s1
    ok (core.result.Result.Ok ret1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual

/-- [gyre::member::{gyre::member::Member}::key_from]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.key_from
  (self : member.Member) (dealer : Std.U32) (body : Slice Std.U8)
  («at» : Std.Usize) :
  Result (Option (Array Std.U8 32#usize))
  := do
  if dealer = self.links.me
  then let a := Array.repeat 32#usize 0#u8
       ok (some a)
  else
    let i ← transport.SEAL_BYTES
    let i1 ← «at» + i
    let «seal» ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := «at», «end» := i1 }
    let i2 ← transport.SEAL_BYTES
    let i3 ← «at» + i2
    let «name» ← wire.digest_at body i3
    let b ← transport.objected self.shape dealer self.links.me
    if b
    then
      transport.unseal self.shape dealer self.links.me self.spare_seed «seal»
        «name»
    else
      transport.unseal_link self.shape dealer self.links.me self.link «seal»
        «name»

/-- [gyre::member::{gyre::member::Member}::take_keys]: loop body 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop_body]
def _root_.gyre.member.Member.take_keys_loop.body
  (t : task.Task) (a : Array Std.U8 64#usize) (s : member.Stage) (i : Std.U32)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (i1 : Std.U64)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (s1 : deal.Shape) (o : Option deal.Dealing)
  (v1 : alloc.vec.Vec Std.U8) (l : links.Links) (a7 : Array Std.U8 64#usize)
  (o1 : Option (Array Std.U8 64#usize)) (o2 : Option (Array Std.U8 64#usize))
  (i2 : Std.Usize) (s2 : field.Shares) (o3 : Option work.Work)
  (o4 : Option check.Check) (s3 : field.Shares)
  (v2 : alloc.vec.Vec circuit.Ready) (s4 : field.Shares) (s5 : field.Shares)
  (o5 : Option (Array Std.U8 64#usize)) (i3 : Std.Usize)
  (a8 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec finish.Challenge)
  (v4 : alloc.vec.Vec finish.Doubt) (a9 : Array Std.U8 32#usize)
  (o6 : Option task.Share) (v5 : alloc.vec.Vec Std.U8) (b : Bool)
  (dealers : Slice Std.U32) (body : Slice Std.U8)
  (starts : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v6 : alloc.vec.Vec (Array Std.U8 32#usize)) (v7 : alloc.vec.Vec Std.U32)
  (b1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.U32) × Bool) ((alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.U32) × links.Links × Bool))
  := do
  let (o7, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o7 with
  | none => ok (done (v6, v7, l, b1))
  | some k =>
    let i4 ← Slice.index_usize dealers k
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts k
    let o8 ←
      member.Member.key_from
        {
          task := t,
          task_name := a,
          stage := s,
          seen := i,
          batch_seed := a1,
          hedge_seed := a2,
          calls := i1,
          hedge := a3,
          seed := a4,
          spare_seed := a5,
          link := a6,
          hello := v,
          shape := s1,
          dealing := o,
          received := v6,
          missing := v7,
          waiting := v1,
          links := l,
          view := a7,
          stated := o1,
          earlier := o2,
          folds := i2,
          fresh := s2,
          work := o3,
          check := o4,
          «local» := s3,
          ready := v2,
          key := s4,
          key_hat := s5,
          approved := o5,
          first := i3,
          mu := a8,
          challenges := v3,
          doubts := v4,
          rho := a9,
          stored := o6,
          certificate := v5,
          last := b,
          failed := b1
        } i4 body i5
    match o8 with
    | none =>
      let a10 := Array.repeat 32#usize 0#u8
      let v8 ← alloc.vec.Vec.push v6 a10
      let i6 ← Slice.index_usize dealers k
      let b2 ← transport.objected s1 i6 l.me
      if b2
      then ok (cont (iter1, v8, v7, true))
      else
        let i7 ← Slice.index_usize dealers k
        let v9 ← alloc.vec.Vec.push v7 i7
        ok (cont (iter1, v8, v9, b1))
    | some key =>
      let v8 ← alloc.vec.Vec.push v6 key
      ok (cont (iter1, v8, v7, b1))

/-- [gyre::member::{gyre::member::Member}::take_keys]: loop 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop]
def _root_.gyre.member.Member.take_keys_loop
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (a : Array Std.U8 64#usize) (s : member.Stage) (i : Std.U32)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (i1 : Std.U64)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (s1 : deal.Shape) (o : Option deal.Dealing)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U8) (l : links.Links) (a7 : Array Std.U8 64#usize)
  (o1 : Option (Array Std.U8 64#usize)) (o2 : Option (Array Std.U8 64#usize))
  (i2 : Std.Usize) (s2 : field.Shares) (o3 : Option work.Work)
  (o4 : Option check.Check) (s3 : field.Shares)
  (v4 : alloc.vec.Vec circuit.Ready) (s4 : field.Shares) (s5 : field.Shares)
  (o5 : Option (Array Std.U8 64#usize)) (i3 : Std.Usize)
  (a8 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec finish.Challenge)
  (v6 : alloc.vec.Vec finish.Doubt) (a9 : Array Std.U8 32#usize)
  (o6 : Option task.Share) (v7 : alloc.vec.Vec Std.U8) (b : Bool) (b1 : Bool)
  (dealers : Slice Std.U32) (body : Slice Std.U8)
  (starts : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.U32) ×
    links.Links × Bool)
  := do
  loop
    (fun (iter1, v8, v9, b2) => member.Member.take_keys_loop.body t a s i a1 a2
      i1 a3 a4 a5 a6 v s1 o v3 l a7 o1 o2 i2 s2 o3 o4 s3 v4 s4 s5 o5 i3 a8 v5
      v6 a9 o6 v7 b dealers body starts iter1 v8 v9 b2)
    (iter, v1, v2, b1)

/-- [gyre::member::{gyre::member::Member}::take_keys]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.take_keys
  (self : member.Member) (dealers : Slice Std.U32) (body : Slice Std.U8) :
  Result member.Member
  := do
  let starts ← member.Member.parcels self dealers
  let i := Slice.len dealers
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) i
  let i1 := Slice.len dealers
  let (v1, v2, l, b) ←
    member.Member.take_keys_loop { start := 0#usize, «end» := i1 } self.task
      self.task_name self.stage self.seen self.batch_seed self.hedge_seed
      self.calls self.hedge self.seed self.spare_seed self.link self.hello
      self.shape self.dealing v self.missing self.waiting self.links 
      self.view self.stated self.earlier self.folds self.fresh self.work
      self.check self.local self.ready self.key self.key_hat self.approved
      self.first self.mu self.challenges self.doubts self.rho self.stored
      self.certificate self.last self.failed dealers body starts
  ok { self with received := v1, missing := v2, links := l, failed := b }

/-- [gyre::member::{gyre::member::Member}::dealt]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.dealt
  (self : member.Member) (own : deal.Dealing) (dealer : Std.U32)
  (signed : Slice Std.U8) (parcel : Slice Std.U8) :
  Result Bool
  := do
  let size ← deal.Shape.header_len self.shape
  let header ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) signed { «end» := size }
  let fits : Bool ←
    if dealer = self.links.me
    then
      do
      let s ←
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
          Std.U8) header ()
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          own.header ()
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    else
      do
      let b ← deal.header_parses self.shape header
      if b
      then deal.parcel_fits self.shape dealer self.links.me header parcel
      else ok false
  if fits
  then
    let a ← deal.Shape.named self.shape message.OF_HEADER dealer header
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) signed
        { start := size }
    task.Committee.signed self.task.committee dealer message.HEADER a s
  else ok false

/-- [gyre::member::{gyre::member::Member}::well_formed]: loop body 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop_body]
def _root_.gyre.member.Member.well_formed_loop0.body
  (k : task.Kind) (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option task.Sharing)
  (i2 : Std.Usize) (i3 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (a3 : Array Std.U8 64#usize) (s : member.Stage)
  (i4 : Std.U32) (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (i5 : Std.U64) (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (a8 : Array Std.U8 64#usize) (a9 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (a10 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U8)
  (v5 : alloc.vec.Vec Std.U32) (i6 : Std.Usize) (i7 : Std.Usize)
  (o2 : Option deal.Dealing) (v6 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec Std.U8) (i8 : Std.U32)
  (v9 : alloc.vec.Vec Std.U32) (a11 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v11 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v12 : alloc.vec.Vec (Array Std.U8 32#usize)) (a12 : Array Std.U8 64#usize)
  (o3 : Option (Array Std.U8 64#usize)) (o4 : Option (Array Std.U8 64#usize))
  (i9 : Std.Usize) (s1 : field.Shares) (o5 : Option work.Work)
  (o6 : Option check.Check) (s2 : field.Shares)
  (v13 : alloc.vec.Vec circuit.Ready) (s3 : field.Shares) (s4 : field.Shares)
  (o7 : Option (Array Std.U8 64#usize)) (i10 : Std.Usize)
  (a13 : Array Std.U8 64#usize) (v14 : alloc.vec.Vec finish.Challenge)
  (v15 : alloc.vec.Vec finish.Doubt) (a14 : Array Std.U8 32#usize)
  (o8 : Option task.Share) (v16 : alloc.vec.Vec Std.U8) (b : Bool) (b1 : Bool)
  (body : Slice Std.U8) (dealers : alloc.vec.Vec Std.U32) (d : Std.Usize)
  (size : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (own : deal.Dealing)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o9, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o9 with
  | none => ok (done ok1)
  | some k1 =>
    let i11 ← 1#usize + d
    let i12 ← k1 * size
    let i13 ← i11 + i12
    let i14 ← 1#usize + d
    let i15 ← k1 + 1#usize
    let i16 ← i15 * size
    let i17 ← i14 + i16
    let signed ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := i13, «end» := i17 }
    if ok1
    then
      let i18 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          dealers k1
      let i19 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          starts k1
      let i20 ← k1 + 1#usize
      let i21 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          starts i20
      let s5 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
          { start := i19, «end» := i21 }
      let b2 ←
        member.Member.dealt
          {
            task :=
              {
                kind := k,
                committee :=
                  {
                    f := i,
                    t := i1,
                    label := a,
                    origin := a1,
                    parent := a2,
                    keys := v,
                    links := v1
                  },
                sharing := o,
                attempts := i2,
                at_once := i3,
                form := f,
                target := o1
              },
            task_name := a3,
            stage := s,
            seen := i4,
            batch_seed := a4,
            hedge_seed := a5,
            calls := i5,
            hedge := a6,
            seed := a7,
            spare_seed := a8,
            link := a9,
            hello := v2,
            shape :=
              {
                session := a10,
                listed := v3,
                spare := v4,
                objections := v5,
                f := i6,
                len := i7
              },
            dealing := o2,
            received := v6,
            missing := v7,
            waiting := v8,
            links :=
              {
                me := i8,
                members := v9,
                session := a11,
                pad := v10,
                sending := v11,
                checking := v12
              },
            view := a12,
            stated := o3,
            earlier := o4,
            folds := i9,
            fresh := s1,
            work := o5,
            check := o6,
            «local» := s2,
            ready := v13,
            key := s3,
            key_hat := s4,
            approved := o7,
            first := i10,
            mu := a13,
            challenges := v14,
            doubts := v15,
            rho := a14,
            stored := o8,
            certificate := v16,
            last := b,
            failed := b1
          } own i18 signed s5
      if b2
      then ok (cont (iter1, true))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [gyre::member::{gyre::member::Member}::well_formed]: loop 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop]
def _root_.gyre.member.Member.well_formed_loop0
  (iter : core.ops.range.Range Std.Usize) (k : task.Kind) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option task.Sharing)
  (i2 : Std.Usize) (i3 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (a3 : Array Std.U8 64#usize) (s : member.Stage)
  (i4 : Std.U32) (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (i5 : Std.U64) (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (a8 : Array Std.U8 64#usize) (a9 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (a10 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U8)
  (v5 : alloc.vec.Vec Std.U32) (i6 : Std.Usize) (i7 : Std.Usize)
  (o2 : Option deal.Dealing) (v6 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec Std.U8) (i8 : Std.U32)
  (v9 : alloc.vec.Vec Std.U32) (a11 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v11 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v12 : alloc.vec.Vec (Array Std.U8 32#usize)) (a12 : Array Std.U8 64#usize)
  (o3 : Option (Array Std.U8 64#usize)) (o4 : Option (Array Std.U8 64#usize))
  (i9 : Std.Usize) (s1 : field.Shares) (o5 : Option work.Work)
  (o6 : Option check.Check) (s2 : field.Shares)
  (v13 : alloc.vec.Vec circuit.Ready) (s3 : field.Shares) (s4 : field.Shares)
  (o7 : Option (Array Std.U8 64#usize)) (i10 : Std.Usize)
  (a13 : Array Std.U8 64#usize) (v14 : alloc.vec.Vec finish.Challenge)
  (v15 : alloc.vec.Vec finish.Doubt) (a14 : Array Std.U8 32#usize)
  (o8 : Option task.Share) (v16 : alloc.vec.Vec Std.U8) (b : Bool) (b1 : Bool)
  (body : Slice Std.U8) (dealers : alloc.vec.Vec Std.U32) (d : Std.Usize)
  (size : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (own : deal.Dealing)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => member.Member.well_formed_loop0.body k i i1 a a1 a2 v
      v1 o i2 i3 f o1 a3 s i4 a4 a5 i5 a6 a7 a8 a9 v2 a10 v3 v4 v5 i6 i7 o2 v6
      v7 v8 i8 v9 a11 v10 v11 v12 a12 o3 o4 i9 s1 o5 o6 s2 v13 s3 s4 o7 i10 a13
      v14 v15 a14 o8 v16 b b1 body dealers d size starts own iter1 ok2)
    (iter, ok1)

/-- [gyre::member::{gyre::member::Member}::well_formed]: loop body 1:
    Source: 'gyre/src/member.rs' -/
@[rust_loop_body]
def _root_.gyre.member.Member.well_formed_loop1.body
  (k : task.Kind) (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option task.Sharing)
  (i2 : Std.Usize) (i3 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (a3 : Array Std.U8 64#usize) (s : member.Stage)
  (i4 : Std.U32) (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (i5 : Std.U64) (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (a8 : Array Std.U8 64#usize) (a9 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (a10 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U8)
  (v5 : alloc.vec.Vec Std.U32) (i6 : Std.Usize) (i7 : Std.Usize)
  (o2 : Option deal.Dealing) (v6 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec Std.U8) (i8 : Std.U32)
  (v9 : alloc.vec.Vec Std.U32) (a11 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v11 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v12 : alloc.vec.Vec (Array Std.U8 32#usize)) (a12 : Array Std.U8 64#usize)
  (o3 : Option (Array Std.U8 64#usize)) (o4 : Option (Array Std.U8 64#usize))
  (i9 : Std.Usize) (s1 : field.Shares) (o5 : Option work.Work)
  (o6 : Option check.Check) (s2 : field.Shares)
  (v13 : alloc.vec.Vec circuit.Ready) (s3 : field.Shares) (s4 : field.Shares)
  (o7 : Option (Array Std.U8 64#usize)) (i10 : Std.Usize)
  (a13 : Array Std.U8 64#usize) (v14 : alloc.vec.Vec finish.Challenge)
  (v15 : alloc.vec.Vec finish.Doubt) (a14 : Array Std.U8 32#usize)
  (o8 : Option task.Share) (v16 : alloc.vec.Vec Std.U8) (b : Bool) (b1 : Bool)
  (body : Slice Std.U8) (dealers : alloc.vec.Vec Std.U32) (d : Std.Usize)
  (size : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (own : deal.Dealing)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o9, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o9 with
  | none => ok (done ok1)
  | some k1 =>
    let i11 ← 1#usize + d
    let i12 ← k1 * size
    let i13 ← i11 + i12
    let i14 ← 1#usize + d
    let i15 ← k1 + 1#usize
    let i16 ← i15 * size
    let i17 ← i14 + i16
    let signed ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := i13, «end» := i17 }
    if ok1
    then
      let i18 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          dealers k1
      let i19 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          starts k1
      let i20 ← k1 + 1#usize
      let i21 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          starts i20
      let s5 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
          { start := i19, «end» := i21 }
      let b2 ←
        member.Member.dealt
          {
            task :=
              {
                kind := k,
                committee :=
                  {
                    f := i,
                    t := i1,
                    label := a,
                    origin := a1,
                    parent := a2,
                    keys := v,
                    links := v1
                  },
                sharing := o,
                attempts := i2,
                at_once := i3,
                form := f,
                target := o1
              },
            task_name := a3,
            stage := s,
            seen := i4,
            batch_seed := a4,
            hedge_seed := a5,
            calls := i5,
            hedge := a6,
            seed := a7,
            spare_seed := a8,
            link := a9,
            hello := v2,
            shape :=
              {
                session := a10,
                listed := v3,
                spare := v4,
                objections := v5,
                f := i6,
                len := i7
              },
            dealing := o2,
            received := v6,
            missing := v7,
            waiting := v8,
            links :=
              {
                me := i8,
                members := v9,
                session := a11,
                pad := v10,
                sending := v11,
                checking := v12
              },
            view := a12,
            stated := o3,
            earlier := o4,
            folds := i9,
            fresh := s1,
            work := o5,
            check := o6,
            «local» := s2,
            ready := v13,
            key := s3,
            key_hat := s4,
            approved := o7,
            first := i10,
            mu := a13,
            challenges := v14,
            doubts := v15,
            rho := a14,
            stored := o8,
            certificate := v16,
            last := b,
            failed := b1
          } own i18 signed s5
      if b2
      then ok (cont (iter1, true))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [gyre::member::{gyre::member::Member}::well_formed]: loop 1:
    Source: 'gyre/src/member.rs' -/
@[rust_loop]
def _root_.gyre.member.Member.well_formed_loop1
  (iter : core.ops.range.Range Std.Usize) (k : task.Kind) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option task.Sharing)
  (i2 : Std.Usize) (i3 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (a3 : Array Std.U8 64#usize) (s : member.Stage)
  (i4 : Std.U32) (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (i5 : Std.U64) (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (a8 : Array Std.U8 64#usize) (a9 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (a10 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U8)
  (v5 : alloc.vec.Vec Std.U32) (i6 : Std.Usize) (i7 : Std.Usize)
  (o2 : Option deal.Dealing) (v6 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec Std.U8) (i8 : Std.U32)
  (v9 : alloc.vec.Vec Std.U32) (a11 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v11 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v12 : alloc.vec.Vec (Array Std.U8 32#usize)) (a12 : Array Std.U8 64#usize)
  (o3 : Option (Array Std.U8 64#usize)) (o4 : Option (Array Std.U8 64#usize))
  (i9 : Std.Usize) (s1 : field.Shares) (o5 : Option work.Work)
  (o6 : Option check.Check) (s2 : field.Shares)
  (v13 : alloc.vec.Vec circuit.Ready) (s3 : field.Shares) (s4 : field.Shares)
  (o7 : Option (Array Std.U8 64#usize)) (i10 : Std.Usize)
  (a13 : Array Std.U8 64#usize) (v14 : alloc.vec.Vec finish.Challenge)
  (v15 : alloc.vec.Vec finish.Doubt) (a14 : Array Std.U8 32#usize)
  (o8 : Option task.Share) (v16 : alloc.vec.Vec Std.U8) (b : Bool) (b1 : Bool)
  (body : Slice Std.U8) (dealers : alloc.vec.Vec Std.U32) (d : Std.Usize)
  (size : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (own : deal.Dealing)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => member.Member.well_formed_loop1.body k i i1 a a1 a2 v
      v1 o i2 i3 f o1 a3 s i4 a4 a5 i5 a6 a7 a8 a9 v2 a10 v3 v4 v5 i6 i7 o2 v6
      v7 v8 i8 v9 a11 v10 v11 v12 a12 o3 o4 i9 s1 o5 o6 s2 v13 s3 s4 o7 i10 a13
      v14 v15 a14 o8 v16 b b1 body dealers d size starts own iter1 ok2)
    (iter, ok1)

/-- [gyre::member::{gyre::member::Member}::well_formed]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.well_formed
  (self : member.Member) (body : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Std.U32) × links.Request))
  := do
  let s := alloc.vec.Vec.deref self.shape.listed
  let o ← wire.parties_at body 0#usize s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let d := alloc.vec.Vec.len val
    let i ← deal.Shape.header_len self.shape
    let size ← i + task.ID_SIG_BYTES
    let s1 := alloc.vec.Vec.deref val
    let starts ← member.Member.parcels self s1
    if d < self.task.committee.t
    then ok none
    else
      let s2 := alloc.vec.Vec.deref val
      let i1 ← wire.place s2 self.links.me
      if i1 = d
      then ok none
      else
        let b ←
          task.Kind.Insts.CoreCmpPartialEqKind.eq self.task.kind task.Kind.Sign
        if b
        then
          let i2 := alloc.vec.Vec.len self.shape.listed
          let i3 ← task.Task.attempts_with self.task i2 d
          if i3 = 0#usize
          then ok none
          else
            let i4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) starts d
            let s3 := alloc.vec.Vec.deref val
            let o1 ← links.Request.read body i4 s3 self.shape.f
            let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let o2 ← core.option.Option.as_ref self.dealing
              let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let ok1 ←
                  member.Member.well_formed_loop0
                    { start := 0#usize, «end» := d } self.task.kind
                    self.task.committee.f self.task.committee.t
                    self.task.committee.label self.task.committee.origin
                    self.task.committee.parent self.task.committee.keys
                    self.task.committee.links self.task.sharing
                    self.task.attempts self.task.at_once self.task.form
                    self.task.target self.task_name self.stage self.seen
                    self.batch_seed self.hedge_seed self.calls self.hedge
                    self.seed self.spare_seed self.link self.hello
                    self.shape.session self.shape.listed self.shape.spare
                    self.shape.objections self.shape.f self.shape.len
                    self.dealing self.received self.missing self.waiting
                    self.links.me self.links.members self.links.session
                    self.links.pad self.links.sending self.links.checking
                    self.view self.stated self.earlier self.folds self.fresh
                    self.work self.check self.local self.ready self.key
                    self.key_hat self.approved self.first self.mu
                    self.challenges self.doubts self.rho self.stored
                    self.certificate self.last self.failed body val d size
                    starts val2 true
                if ok1
                then ok (some (val, val1))
                else ok none
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  ((alloc.vec.Vec Std.U32) × links.Request) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                ((alloc.vec.Vec Std.U32) × links.Request) residual
        else
          let i2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) starts d
          let s3 := alloc.vec.Vec.deref val
          let o1 ← links.Request.read body i2 s3 self.shape.f
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let o2 ← core.option.Option.as_ref self.dealing
            let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let ok1 ←
                member.Member.well_formed_loop1
                  { start := 0#usize, «end» := d } self.task.kind
                  self.task.committee.f self.task.committee.t
                  self.task.committee.label self.task.committee.origin
                  self.task.committee.parent self.task.committee.keys
                  self.task.committee.links self.task.sharing
                  self.task.attempts self.task.at_once self.task.form
                  self.task.target self.task_name self.stage self.seen
                  self.batch_seed self.hedge_seed self.calls self.hedge
                  self.seed self.spare_seed self.link self.hello
                  self.shape.session self.shape.listed self.shape.spare
                  self.shape.objections self.shape.f self.shape.len
                  self.dealing self.received self.missing self.waiting
                  self.links.me self.links.members self.links.session
                  self.links.pad self.links.sending self.links.checking
                  self.view self.stated self.earlier self.folds self.fresh
                  self.work self.check self.local self.ready self.key
                  self.key_hat self.approved self.first self.mu self.challenges
                  self.doubts self.rho self.stored self.certificate self.last
                  self.failed body val d size starts val2 true
              if ok1
              then ok (some (val, val1))
              else ok none
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                ((alloc.vec.Vec Std.U32) × links.Request) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              ((alloc.vec.Vec Std.U32) × links.Request) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec Std.U32) × links.Request) residual

/-- [gyre::member::{gyre::member::Member}::test]: loop body 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop_body]
def _root_.gyre.member.Member.test_loop.body
  (t : task.Task) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (l : links.Links) (identity : task.Identity)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (task.Task × links.Links × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, l, out))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
    let out1 ← transport.put_objection out identity t.committee l.me i a
    ok (cont (iter1, out1))

/-- [gyre::member::{gyre::member::Member}::test]: loop 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop]
def _root_.gyre.member.Member.test_loop
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32) (l : links.Links)
  (identity : task.Identity) (out : alloc.vec.Vec Std.U8) :
  Result (task.Task × links.Links × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => member.Member.test_loop.body t a v l identity iter1
      out1)
    (iter, out)

/-- [gyre::member::{gyre::member::Member}::test]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.test
  (self : member.Member) (me : Option task.Identity) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let o ← member.Member.well_formed self body
  let r ← core.option.Option.ok_or o message.Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (dealers, request) := val
    let i := alloc.vec.Vec.len self.received
    let i1 := alloc.vec.Vec.len dealers
    if i = i1
    then
      let s := alloc.vec.Vec.deref dealers
      let (v, self1) ← member.Member.test_points self s body request
      ok (core.result.Result.Ok v, self1)
    else
      let r1 ← core.option.Option.ok_or me message.Abort.OutOfTurn
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s := alloc.vec.Vec.deref dealers
        let self1 ← member.Member.take_keys self s body
        let b ← alloc.vec.Vec.is_empty Global self1.missing
        if b
        then
          let s1 := alloc.vec.Vec.deref dealers
          let (v, self2) ← member.Member.test_points self1 s1 body request
          ok (core.result.Result.Ok v, self2)
        else
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ message.OBJECT ] :
              Array Std.U8 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let i2 := alloc.vec.Vec.len self1.missing
          let (t, l, out) ←
            member.Member.test_loop { start := 0#usize, «end» := i2 }
              self1.task self1.hedge self1.missing self1.links val1 ret
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 body
          ok (core.result.Result.Ok out,
            {
              self1
                with
                task := t,
                stage := member.Stage.Objected,
                waiting := v,
                links := l
            })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort)
            residual
        ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
    ok (r1, self)

/-- [gyre::member::hello_statement]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.hello_statement
  (task1 : Array Std.U8 64#usize) (party : Std.U32) (head : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice task1)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← lift (UScalar.cast .U8 party)
  let bytes1 ← alloc.vec.Vec.push bytes i
  let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 head
  let s1 := alloc.vec.Vec.deref bytes2
  hash.digest message.OF_HELLO s1

/-- [gyre::member::HELLO_HEAD]
    Source: 'gyre/src/member.rs' -/
@[global_simps, irreducible]
def _root_.gyre.member.HELLO_HEAD : Result Std.Usize := do
  let i ← ext.KEM_BYTES
  64#usize + i

/-- [gyre::member::HELLO_BYTES]
    Source: 'gyre/src/member.rs' -/
@[global_simps, irreducible]
def _root_.gyre.member.HELLO_BYTES : Result Std.Usize := do
  let i ← member.HELLO_HEAD
  i + task.ID_SIG_BYTES

/-- [gyre::member::hello_holds]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.hello_holds
  (who : task.Committee) (task1 : Array Std.U8 64#usize) (party : Std.U32)
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result Bool
  := do
  let i ← member.HELLO_HEAD
  let i1 ← «at» + i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i1 }
  let what ← member.hello_statement task1 party s
  let i2 ← «at» + 64#usize
  let i3 ← member.HELLO_HEAD
  let i4 ← «at» + i3
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := i2, «end» := i4 }
  let b ← ext.valid_key s1
  if b
  then
    let i5 ← member.HELLO_HEAD
    let i6 ← «at» + i5
    let i7 ← member.HELLO_BYTES
    let i8 ← «at» + i7
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i6, «end» := i8 }
    task.Committee.signed who party message.HELLO what s2
  else ok false

/-- [gyre::member::shape_of]: loop body 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop_body]
def _root_.gyre.member.shape_of_loop.body
  (who : task.Committee) (start : Slice Std.U8)
  («name» : Array Std.U8 64#usize) (listed : alloc.vec.Vec Std.U32)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (spare : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spare)
  | some k =>
    let i ← 1#usize + m
    let i1 ← member.HELLO_BYTES
    let i2 ← k * i1
    let «at» ← i + i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        listed k
    let b ← member.hello_holds who «name» i3 start «at»
    if b
    then
      let i4 ← «at» + 64#usize
      let i5 ← member.HELLO_HEAD
      let i6 ← «at» + i5
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) start
          { start := i4, «end» := i6 }
      let spare1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 spare s
      ok (cont (iter1, spare1))
    else ok (cont (iter1, spare))

/-- [gyre::member::shape_of]: loop 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop]
def _root_.gyre.member.shape_of_loop
  (iter : core.ops.range.Range Std.Usize) (who : task.Committee)
  (start : Slice Std.U8) («name» : Array Std.U8 64#usize)
  (listed : alloc.vec.Vec Std.U32) (m : Std.Usize)
  (spare : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, spare1) => member.shape_of_loop.body who start «name» listed m
      iter1 spare1)
    (iter, spare)

/-- [gyre::member::shape_of]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.shape_of
  (task1 : task.Task) (start : Slice Std.U8) : Result (Option deal.Shape) := do
  let «name» ← task.Task.name task1
  let v ← task.Committee.parties task1.committee
  let s := alloc.vec.Vec.deref v
  let o ← wire.parties_at start 0#usize s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let m := alloc.vec.Vec.len val
    let i := alloc.vec.Vec.len val
    let i1 ← member.HELLO_BYTES
    let i2 ← 1#usize + i1
    let i3 ← i * i2
    let «end» ← 1#usize + i3
    if m < task1.committee.t
    then ok none
    else
      let i4 ← task1.committee.t + task1.committee.f
      if m > i4
      then ok none
      else
        let i5 := Slice.len start
        if i5 < «end»
        then ok none
        else
          let s1 := alloc.vec.Vec.deref val
          let o1 ← transport.objections_at task1.committee s1 start «end»
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i6 ← ext.KEM_BYTES
            let i7 ← m * i6
            let spare := alloc.vec.Vec.with_capacity Std.U8 i7
            let spare1 ←
              member.shape_of_loop { start := 0#usize, «end» := m }
                task1.committee start «name» val m spare
            let i8 := alloc.vec.Vec.len spare1
            let i9 ← ext.KEM_BYTES
            let i10 ← m * i9
            if i8 != i10
            then ok none
            else
              let s2 ← lift (Array.to_slice «name»)
              let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
              let i11 ← member.HELLO_HEAD
              let i12 ← member.HELLO_BYTES
              let (_, bytes1) ← wire.put_unsigned bytes start 0#usize i11 i12
              let i13 ← transport.OBJECTION_BYTES
              let bytes2 ← wire.put_heads bytes1 start «end» 2#usize i13
              let s3 := alloc.vec.Vec.deref bytes2
              let a ← hash.digest message.OF_BATCH s3
              let i14 ← task.Task.rows task1 m
              let i15 ← i14 + 16#usize
              ok (some
                {
                  session := a,
                  listed := val,
                  spare := spare1,
                  objections := val1,
                  f := task1.committee.f,
                  len := i15
                })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              deal.Shape residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      deal.Shape residual

/-- [gyre::member::{gyre::member::Member}::start]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.start
  (self : member.Member) (me : Option task.Identity) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let r ← core.option.Option.ok_or me message.Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← member.shape_of self.task body
    let r1 ← core.option.Option.ok_or o message.Abort.Malformed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let m := alloc.vec.Vec.len val1.listed
      let i ← 1#usize + m
      let s := alloc.vec.Vec.deref val1.listed
      let i1 ← wire.place s self.links.me
      let i2 ← member.HELLO_BYTES
      let i3 ← i1 * i2
      let «at» ← i + i3
      let s1 := alloc.vec.Vec.deref val1.listed
      let i4 ← wire.place s1 self.links.me
      if i4 = m
      then ok (core.result.Result.Err message.Abort.Malformed, self)
      else
        let i5 ← member.HELLO_HEAD
        let i6 ← «at» + i5
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
            { start := «at», «end» := i6 }
        let i7 ← member.HELLO_HEAD
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) self.hello { «end» := i7 }
        let b ←
          core.cmp.PartialEq.ne.trait_default
            (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s2 s3
        if b
        then ok (core.result.Result.Err message.Abort.Malformed, self)
        else
          let a ← hash.session_seed self.batch_seed val1.session self.links.me
          let a1 ←
            Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) self.batch_seed
          let sealed ←
            transport.seals val1 self.task.committee self.links.me a self.link
          let s4 := alloc.vec.Vec.deref sealed
          let dealing ← deal.deal val1 self.links.me a s4
          let s5 := alloc.vec.Vec.deref dealing.header
          ct.open_slice core.marker.CopyU8 s5
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ message.DEAL ] :
              Array Std.U8 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let s6 := alloc.vec.Vec.deref dealing.header
          let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s6
          let s7 := alloc.vec.Vec.deref dealing.header
          let a2 ← deal.Shape.named val1 message.OF_HEADER self.links.me s7
          let v ← task.Identity.sign_under val message.HEADER a2 self.hedge
          let s8 := alloc.vec.Vec.deref v
          let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s8
          let s9 := alloc.vec.Vec.deref dealing.parcels
          let ret3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret2 s9
          ok (core.result.Result.Ok ret3,
            {
              self
                with
                stage := member.Stage.Dealt,
                batch_seed := a1,
                seed := a,
                shape := val1,
                dealing :=
                  (some { dealing with parcels := (alloc.vec.Vec.new Std.U8) })
            })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
    ok (r1, self)

/-- [gyre::member::{gyre::member::Member}::handle_early]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.handle_early
  (self : member.Member) (me : Option task.Identity) (kind : Std.U8)
  (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  match kind with
  | 1#uscalar => member.Member.start self me body
  | 2#uscalar => member.Member.test self me body
  | 11#uscalar => let r ← member.Member.answer self body
                  ok (r, self)
  | 12#uscalar => member.Member.answered self body
  | 3#uscalar => member.Member.sums self body
  | 4#uscalar =>
    let r ← member.Member.requested self body 0#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← member.Member.parts self val
      ok (core.result.Result.Ok v, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame message.Abort) residual
      ok (r1, self)
  | 5#uscalar => member.Member.echoed_view self body
  | 6#uscalar => member.Member.opened_ends self body
  | 8#uscalar =>
    let (v, self1) ←
      member.Member.echo { self with stage := member.Stage.Voted }
        message.ON_VOTE
    ok (core.result.Result.Ok v, self1)
  | _ => member.Member.voted self body

/-- [gyre::member::{gyre::member::Member}::handle]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.handle
  (self : member.Member) (me : Option task.Identity) (kind : Std.U8)
  (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let b ← member.takes self.stage kind
  if b
  then member.Member.handle_early self me kind body
  else online.Member.handle_use self me kind body

/-- [gyre::member::{gyre::member::Member}::count]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.count
  (self : member.Member) (kind : Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ kind ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a ← lift (core.num.U32.to_le_bytes self.seen)
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s

/-- [gyre::member::{gyre::member::Member}::deliver]: loop body 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop_body]
def _root_.gyre.member.Member.deliver_loop.body
  (me : Option task.Identity) (delivery : Slice Std.U8) (self : member.Member)
  (result : core.result.Result (alloc.vec.Vec Std.U8) message.Abort)
  («at» : Std.Usize) :
  Result (ControlFlow (member.Member × (core.result.Result (alloc.vec.Vec
    Std.U8) message.Abort) × Std.Usize) (member.Member × (core.result.Result
    (alloc.vec.Vec Std.U8) message.Abort)))
  := do
  let i := Slice.len delivery
  if «at» < i
  then
    let (number, len) ← member.frame delivery «at»
    if len > 0#usize
    then
      if number = core.num.U32.MAX
      then
        let i1 ← «at» + 8#usize
        let i2 ← «at» + 8#usize
        let i3 ← i2 + len
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) delivery
            { start := i1, «end» := i3 }
        let result1 ← member.Member.attest self me s
        let at1 := Slice.len delivery
        ok (cont (self, result1, at1))
      else
        if len = 0#usize
        then
          let at1 := Slice.len delivery
          ok (cont (self, core.result.Result.Err message.Abort.Malformed, at1))
        else
          if number > self.seen
          then
            let at1 := Slice.len delivery
            ok (cont (self, core.result.Result.Err message.Abort.Malformed,
              at1))
          else
            let i1 ← core.num.U32.MAX - 1#u32
            if number = i1
            then
              let at1 := Slice.len delivery
              ok (cont (self, core.result.Result.Err message.Abort.Malformed,
                at1))
            else
              if number < self.seen
              then
                let i2 ← 8#usize + len
                let at1 ← «at» + i2
                ok (cont (self, result, at1))
              else
                let i2 ← «at» + 8#usize
                let i3 ← i2 + len
                let i4 := Slice.len delivery
                let i5 ← «at» + 8#usize
                let i6 ← Slice.index_usize delivery i5
                let i7 ← «at» + 9#usize
                let i8 ← «at» + 8#usize
                let i9 ← i8 + len
                let s ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                    delivery { start := i7, «end» := i9 }
                let (result1, self1) ←
                  member.Member.handle { self with last := (i3 = i4) } me i6 s
                let b ← core.result.Result.is_ok result1
                if b
                then
                  let i10 ← self1.seen + 1#u32
                  let i11 ← 8#usize + len
                  let at1 ← «at» + i11
                  ok (cont ({ self1 with seen := i10 }, result1, at1))
                else
                  let at1 := Slice.len delivery
                  ok (cont (self1, result1, at1))
    else
      if len = 0#usize
      then
        let at1 := Slice.len delivery
        ok (cont (self, core.result.Result.Err message.Abort.Malformed, at1))
      else
        if number > self.seen
        then
          let at1 := Slice.len delivery
          ok (cont (self, core.result.Result.Err message.Abort.Malformed, at1))
        else
          let i1 ← core.num.U32.MAX - 1#u32
          if number = i1
          then
            let at1 := Slice.len delivery
            ok (cont (self, core.result.Result.Err message.Abort.Malformed,
              at1))
          else
            if number < self.seen
            then
              let i2 ← 8#usize + len
              let at1 ← «at» + i2
              ok (cont (self, result, at1))
            else
              let i2 ← «at» + 8#usize
              let i3 ← i2 + len
              let i4 := Slice.len delivery
              let i5 ← «at» + 8#usize
              let i6 ← Slice.index_usize delivery i5
              let i7 ← «at» + 9#usize
              let i8 ← «at» + 8#usize
              let i9 ← i8 + len
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) delivery
                  { start := i7, «end» := i9 }
              let (result1, self1) ←
                member.Member.handle { self with last := (i3 = i4) } me i6 s
              let b ← core.result.Result.is_ok result1
              if b
              then
                let i10 ← self1.seen + 1#u32
                let i11 ← 8#usize + len
                let at1 ← «at» + i11
                ok (cont ({ self1 with seen := i10 }, result1, at1))
              else
                let at1 := Slice.len delivery
                ok (cont (self1, result1, at1))
  else ok (done (self, result))

/-- [gyre::member::{gyre::member::Member}::deliver]: loop 0:
    Source: 'gyre/src/member.rs' -/
@[rust_loop]
def _root_.gyre.member.Member.deliver_loop
  (self : member.Member) (me : Option task.Identity) (delivery : Slice Std.U8)
  (result : core.result.Result (alloc.vec.Vec Std.U8) message.Abort)
  («at» : Std.Usize) :
  Result (member.Member × (core.result.Result (alloc.vec.Vec Std.U8)
    message.Abort))
  := do
  loop
    (fun (self1, result1, at1) => member.Member.deliver_loop.body me delivery
      self1 result1 at1)
    (self, result, «at»)

/-- [gyre::member::{gyre::member::Member}::deliver]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.deliver
  (self : member.Member) (me : Option task.Identity) (delivery : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let i ← lift (core.num.U64.wrapping_add self.calls 1#u64)
  let a ← hash.hedge self.hedge_seed i
  let b ← core.slice.Slice.is_empty delivery
  let result ←
    if b
    then
      do
      let v ←
        member.Member.count { self with calls := i, hedge := a } message.SEEN
      ok (core.result.Result.Ok v)
    else ok (core.result.Result.Err message.Abort.OutOfTurn)
  let (self1, result1) ←
    member.Member.deliver_loop { self with calls := i, hedge := a } me delivery
      result 0#usize
  match result1 with
  | core.result.Result.Ok _ => ok (result1, self1)
  | core.result.Result.Err a1 =>
    match a1 with
    | message.Abort.Malformed => ok (result1, self1)
    | message.Abort.OutOfTurn => ok (result1, self1)
    | message.Abort.TooFew =>
      let v ← member.Member.count self1 message.LACK
      ok (core.result.Result.Ok v, self1)
    | message.Abort.NotApproved =>
      let v ← member.Member.count self1 message.LACK
      ok (core.result.Result.Ok v, self1)

/-- [gyre::member::{gyre::member::Member}::lists]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.lists
  (self : member.Member) (me : Option task.Identity) : Result Bool := do
  match me with
  | none => ok true
  | some id =>
    let i ← lift (UScalar.cast .Usize self.links.me)
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.task.committee.keys i1
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v id.public

/-- [gyre::member::{gyre::member::Member}::step]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.step
  (self : member.Member) (me : Option task.Identity) (delivery : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) message.Abort) ×
    member.Member)
  := do
  let b ← member.Member.lists self me
  if b
  then member.Member.deliver self me delivery
  else ok (core.result.Result.Err message.Abort.NotApproved, self)

/-- [gyre::member::{impl core::ops::drop::Drop for gyre::member::Member}::drop]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.Insts.CoreOpsDropDrop.drop
  (self : member.Member) : Result member.Member := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.spare_seed
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.batch_seed
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.hedge_seed
  let a4 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.hedge
  let a5 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.link
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.received
  ok
    {
      self
        with
        batch_seed := a2,
        hedge_seed := a3,
        hedge := a4,
        seed := a,
        spare_seed := a1,
        link := a5,
        received := v
    }

/-- [gyre::member::{gyre::member::Member}::blank]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.blank
  (task1 : task.Task) (party : Std.U32) : Result member.Member := do
  let a := Array.repeat 64#usize 0#u8
  let a1 ← task.Task.name task1
  let a2 := Array.repeat 64#usize 0#u8
  let a3 := Array.repeat 64#usize 0#u8
  let a4 := Array.repeat 64#usize 0#u8
  let a5 := Array.repeat 32#usize 0#u8
  let a6 := Array.repeat 64#usize 0#u8
  let a7 := Array.repeat 64#usize 0#u8
  let a8 := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice (Std.Array.empty Std.U32))
  let s1 ← lift (Array.to_slice (Std.Array.empty (Array Std.U8 32#usize)))
  let s2 ← lift (Array.to_slice (Std.Array.empty (Array Std.U8 32#usize)))
  let l ← links.Links.new a8 party s s1 s2
  let a9 := Array.repeat 64#usize 0#u8
  let s3 ← field.Shares.zeros 0#usize
  let s4 ← field.Shares.zeros 0#usize
  let s5 ← field.Shares.zeros 0#usize
  let s6 ← field.Shares.zeros 0#usize
  let a10 := Array.repeat 64#usize 0#u8
  let a11 := Array.repeat 32#usize 0#u8
  ok
    {
      task := task1,
      task_name := a1,
      stage := member.Stage.Hello,
      seen := 0#u32,
      batch_seed := a2,
      hedge_seed := a3,
      calls := 0#u64,
      hedge := a4,
      seed := a5,
      spare_seed := a6,
      link := a7,
      hello := (alloc.vec.Vec.new Std.U8),
      shape :=
        {
          session := a,
          listed := (alloc.vec.Vec.new Std.U32),
          spare := (alloc.vec.Vec.new Std.U8),
          objections := (alloc.vec.Vec.new Std.U32),
          f := task1.committee.f,
          len := 0#usize
        },
      dealing := none,
      received := (alloc.vec.Vec.new (Array Std.U8 32#usize)),
      missing := (alloc.vec.Vec.new Std.U32),
      waiting := (alloc.vec.Vec.new Std.U8),
      links := l,
      view := a9,
      stated := none,
      earlier := none,
      folds := 0#usize,
      fresh := s3,
      work := none,
      check := none,
      «local» := s4,
      ready := (alloc.vec.Vec.new circuit.Ready),
      key := s5,
      key_hat := s6,
      approved := none,
      first := 0#usize,
      mu := a10,
      challenges := (alloc.vec.Vec.new finish.Challenge),
      doubts := (alloc.vec.Vec.new finish.Doubt),
      rho := a11,
      stored := none,
      certificate := (alloc.vec.Vec.new Std.U8),
      last := true,
      failed := false
    }

/-- [gyre::member::{gyre::member::Member}::replay]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.replay
  (task1 : task.Task) (party : Std.U32) (shape : deal.Shape)
  (seed : Array Std.U8 32#usize) (dealing : deal.Dealing)
  (received : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result member.Member
  := do
  let member1 ← member.Member.blank task1 party
  ok
    {
      member1
        with
        stage := member.Stage.Dealt,
        seen := 1#u32,
        seed,
        shape,
        dealing := (some dealing),
        received
    }

/-- [gyre::member::{impl core::clone::Clone for gyre::member::Stage}::clone]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Stage.Insts.CoreCloneClone.clone
  (self : member.Stage) : Result member.Stage := do
  ok self

/-- Trait implementation: [gyre::member::{impl core::clone::Clone for gyre::member::Stage}]
    Source: 'gyre/src/member.rs' -/
@[reducible]
def _root_.gyre.member.Stage.Insts.CoreCloneClone : core.clone.Clone member.Stage := {
  clone := member.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre::member::{impl core::marker::Copy for gyre::member::Stage}]
    Source: 'gyre/src/member.rs' -/
@[reducible]
def _root_.gyre.member.Stage.Insts.CoreMarkerCopy : core.marker.Copy member.Stage := {
  cloneInst := member.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre::member::{impl core::marker::StructuralPartialEq for gyre::member::Stage}]
    Source: 'gyre/src/member.rs' -/
@[reducible]
def _root_.gyre.member.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq member.Stage := {
}

/-- [gyre::member::{impl core::cmp::Eq for gyre::member::Stage}::assert_fields_are_eq]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : member.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre::member::{impl core::cmp::Eq for gyre::member::Stage}]
    Source: 'gyre/src/member.rs' -/
@[reducible]
def _root_.gyre.member.Stage.Insts.CoreCmpEq : core.cmp.Eq member.Stage := {
  partialEqInst := member.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq := member.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [gyre::member::{impl core::ops::drop::Drop for gyre::member::Member}]
    Source: 'gyre/src/member.rs' -/
@[reducible]
def _root_.gyre.member.Member.Insts.CoreOpsDropDrop : core.ops.drop.Drop member.Member := {
  drop := member.Member.Insts.CoreOpsDropDrop.drop
}

/-- [gyre::member::{gyre::member::Member}::enter]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.enter
  (me : task.Identity) (task1 : task.Task) (party : Std.U32)
  (link : Array Std.U8 64#usize) (share : Option task.Share)
  (fresh : Array Std.U8 64#usize) :
  Result (Option (member.Member × (alloc.vec.Vec Std.U8)))
  := do
  let b ← task.Task.valid task1
  if b
  then
    if party = 0#u32
    then ok none
    else
      let i ← lift (UScalar.cast .Usize party)
      let i1 := alloc.vec.Vec.len task1.committee.keys
      if i > i1
      then ok none
      else
        let z ← hash.link_kem_seed link
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let v ← ext.kem_key a
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U8) v ()
        let s1 ← task.Committee.link_key task1.committee party
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFullSlice Std.U8) s1 ()
        let linked ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s2
        let i2 ← lift (UScalar.cast .Usize party)
        let i3 ← i2 - 1#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) task1.committee.keys i3
        let b1 ←
          alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v1
            me.public
        if b1
        then ok none
        else
          if linked
          then
            let b2 ←
              task.Kind.Insts.CoreCmpPartialEqKind.eq task1.kind
                task.Kind.Keygen
            if b2
            then
              let b3 := core.option.Option.is_some share
              if b3
              then ok none
              else
                let member1 ← member.Member.blank task1 party
                match member1.task.sharing with
                | none =>
                  let a1 ← hash.hedge_seed link fresh member1.task_name
                  let a2 ← hash.batch_seed link fresh member1.task_name
                  let a3 ← hash.spare_seed link fresh member1.task_name
                  let a4 ← hash.nonce link fresh member1.task_name
                  let s3 ← lift (Array.to_slice a4)
                  let hello ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
                  let v2 ← ext.kem_key a3
                  let s4 := alloc.vec.Vec.deref v2
                  let hello1 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hello s4
                  let hedge ← hash.hedge a1 0#u64
                  let s5 := alloc.vec.Vec.deref hello1
                  let a5 ← member.hello_statement member1.task_name party s5
                  let sig ← task.Identity.sign_under me message.HELLO a5 hedge
                  let s6 := alloc.vec.Vec.deref sig
                  let hello2 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hello1
                      s6
                  let s7 := alloc.vec.Vec.deref hello2
                  ct.open_slice core.marker.CopyU8 s7
                  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 hello2
                  ok (some
                    ({
                       member1
                         with
                         batch_seed := a2,
                         hedge_seed := a1,
                         spare_seed := a3,
                         link,
                         hello := v3
                     }, hello2))
                | some sharing =>
                  let cf ←
                    core.option.Option.Insts.CoreOpsTry_traitTry.branch share
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue val =>
                    let b4 ←
                      core.array.equality.PartialEqArray.eq
                        core.cmp.PartialEqU8 val.sharing.name sharing.name
                    let named : Bool ←
                      if b4
                      then
                        do
                        let a1 ← task.Committee.name member1.task.committee
                        core.array.equality.PartialEqArray.eq
                          core.cmp.PartialEqU8 val.committee a1
                      else ok false
                    if named
                    then
                      if val.party != party
                      then ok none
                      else
                        let b5 ←
                          core.cmp.PartialEq.ne.trait_default
                            circuit.Form.Insts.CoreCmpPartialEqForm val.form
                            member1.task.form
                        if b5
                        then ok none
                        else
                          let b6 ←
                            alloc.vec.partial_eq.PartialEqVec.ne
                              core.cmp.PartialEqU32 val.sharing.key.t
                              sharing.key.t
                          if b6
                          then ok none
                          else
                            let b7 ←
                              core.array.equality.PartialEqArray.ne
                                core.cmp.PartialEqU8 val.sharing.key.rho
                                sharing.key.rho
                            if b7
                            then ok none
                            else
                              let a1 ←
                                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                  (Array.Insts.ZeroizeZeroize 64#usize
                                  (zeroize.Zeroize.Blanket
                                  U8.Insts.ZeroizeDefaultIsZeroes)) val.link
                              let b8 ← wire.same a1 link
                              if b8
                              then
                                let s3 ← field.Shares.copy val.s1
                                let v2 := val.s1
                                let s4 := alloc.vec.Vec.deref v2
                                let s5 ← finish.transformed sharing.key s4
                                let a2 ←
                                  hash.hedge_seed link fresh member1.task_name
                                let a3 ←
                                  hash.batch_seed link fresh member1.task_name
                                let a4 ←
                                  hash.spare_seed link fresh member1.task_name
                                let a5 ←
                                  hash.nonce link fresh member1.task_name
                                let s6 ← lift (Array.to_slice a5)
                                let hello ←
                                  alloc.slice.Slice.to_vec core.clone.CloneU8
                                    s6
                                let v3 ← ext.kem_key a4
                                let s7 := alloc.vec.Vec.deref v3
                                let hello1 ←
                                  alloc.vec.Vec.extend_from_slice
                                    core.clone.CloneU8 hello s7
                                let hedge ← hash.hedge a2 0#u64
                                let s8 := alloc.vec.Vec.deref hello1
                                let a6 ←
                                  member.hello_statement member1.task_name
                                    party s8
                                let sig ←
                                  task.Identity.sign_under me message.HELLO a6
                                    hedge
                                let s9 := alloc.vec.Vec.deref sig
                                let hello2 ←
                                  alloc.vec.Vec.extend_from_slice
                                    core.clone.CloneU8 hello1 s9
                                let s10 := alloc.vec.Vec.deref hello2
                                ct.open_slice core.marker.CopyU8 s10
                                let v4 ←
                                  alloc.vec.CloneVec.clone core.clone.CloneU8
                                    hello2
                                ok (some
                                  ({
                                     member1
                                       with
                                       batch_seed := a3,
                                       hedge_seed := a2,
                                       spare_seed := a4,
                                       link,
                                       hello := v4,
                                       key := s3,
                                       key_hat := s5
                                   }, hello2))
                              else ok none
                    else ok none
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                      (member.Member × (alloc.vec.Vec Std.U8)) residual
            else
              let member1 ← member.Member.blank task1 party
              match member1.task.sharing with
              | none =>
                let a1 ← hash.hedge_seed link fresh member1.task_name
                let a2 ← hash.batch_seed link fresh member1.task_name
                let a3 ← hash.spare_seed link fresh member1.task_name
                let a4 ← hash.nonce link fresh member1.task_name
                let s3 ← lift (Array.to_slice a4)
                let hello ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
                let v2 ← ext.kem_key a3
                let s4 := alloc.vec.Vec.deref v2
                let hello1 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hello s4
                let hedge ← hash.hedge a1 0#u64
                let s5 := alloc.vec.Vec.deref hello1
                let a5 ← member.hello_statement member1.task_name party s5
                let sig ← task.Identity.sign_under me message.HELLO a5 hedge
                let s6 := alloc.vec.Vec.deref sig
                let hello2 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hello1 s6
                let s7 := alloc.vec.Vec.deref hello2
                ct.open_slice core.marker.CopyU8 s7
                let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 hello2
                ok (some
                  ({
                     member1
                       with
                       batch_seed := a2,
                       hedge_seed := a1,
                       spare_seed := a3,
                       link,
                       hello := v3
                   }, hello2))
              | some sharing =>
                let cf ←
                  core.option.Option.Insts.CoreOpsTry_traitTry.branch share
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let b3 ←
                    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                      val.sharing.name sharing.name
                  let named : Bool ←
                    if b3
                    then
                      do
                      let a1 ← task.Committee.name member1.task.committee
                      core.array.equality.PartialEqArray.eq
                        core.cmp.PartialEqU8 val.committee a1
                    else ok false
                  if named
                  then
                    if val.party != party
                    then ok none
                    else
                      let b4 ←
                        core.cmp.PartialEq.ne.trait_default
                          circuit.Form.Insts.CoreCmpPartialEqForm val.form
                          member1.task.form
                      if b4
                      then ok none
                      else
                        let b5 ←
                          alloc.vec.partial_eq.PartialEqVec.ne
                            core.cmp.PartialEqU32 val.sharing.key.t
                            sharing.key.t
                        if b5
                        then ok none
                        else
                          let b6 ←
                            core.array.equality.PartialEqArray.ne
                              core.cmp.PartialEqU8 val.sharing.key.rho
                              sharing.key.rho
                          if b6
                          then ok none
                          else
                            let a1 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (Array.Insts.ZeroizeZeroize 64#usize
                                (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes)) val.link
                            let b7 ← wire.same a1 link
                            if b7
                            then
                              let s3 ← field.Shares.copy val.s1
                              let v2 := val.s1
                              let s4 := alloc.vec.Vec.deref v2
                              let s5 ← finish.transformed sharing.key s4
                              let a2 ←
                                hash.hedge_seed link fresh member1.task_name
                              let a3 ←
                                hash.batch_seed link fresh member1.task_name
                              let a4 ←
                                hash.spare_seed link fresh member1.task_name
                              let a5 ← hash.nonce link fresh member1.task_name
                              let s6 ← lift (Array.to_slice a5)
                              let hello ←
                                alloc.slice.Slice.to_vec core.clone.CloneU8 s6
                              let v3 ← ext.kem_key a4
                              let s7 := alloc.vec.Vec.deref v3
                              let hello1 ←
                                alloc.vec.Vec.extend_from_slice
                                  core.clone.CloneU8 hello s7
                              let hedge ← hash.hedge a2 0#u64
                              let s8 := alloc.vec.Vec.deref hello1
                              let a6 ←
                                member.hello_statement member1.task_name party
                                  s8
                              let sig ←
                                task.Identity.sign_under me message.HELLO a6
                                  hedge
                              let s9 := alloc.vec.Vec.deref sig
                              let hello2 ←
                                alloc.vec.Vec.extend_from_slice
                                  core.clone.CloneU8 hello1 s9
                              let s10 := alloc.vec.Vec.deref hello2
                              ct.open_slice core.marker.CopyU8 s10
                              let v4 ←
                                alloc.vec.CloneVec.clone core.clone.CloneU8
                                  hello2
                              ok (some
                                ({
                                   member1
                                     with
                                     batch_seed := a3,
                                     hedge_seed := a2,
                                     spare_seed := a4,
                                     link,
                                     hello := v4,
                                     key := s3,
                                     key_hat := s5
                                 }, hello2))
                            else ok none
                  else ok none
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    (member.Member × (alloc.vec.Vec Std.U8)) residual
          else ok none
  else ok none

/-- [gyre::member::{gyre::member::Member}::join]:
    Source: 'gyre/src/member.rs' -/
def _root_.gyre.member.Member.join
  (me : task.Identity) (task1 : task.Task) (party : Std.U32)
  (link : Array Std.U8 64#usize) (held : task.Held task.Share)
  (fresh : Array Std.U8 64#usize) :
  Result (Option (member.Member × (alloc.vec.Vec Std.U8)))
  := do
  match held with
  | task.Held.Nothing => member.Member.enter me task1 party link none fresh
  | task.Held.Whole share =>
    member.Member.enter me task1 party link (some share) fresh
  | task.Held.Damaged => ok none

/-- [gyre::online::request]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.request
  (context : Slice Std.U8) (message1 : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len context
  if i > 255#usize
  then ok none
  else
    let i1 := Slice.len context
    let i2 ← lift (UScalar.cast .U8 i1)
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 0#u8, i2 ] : Array Std.U8
        2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret context
    let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 message1
    ok (some ret2)

/-- [gyre::online::approval]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.approval
  (me : task.Identity) (record : Array Std.U8 64#usize) (key : finish.Key)
  (context : Slice Std.U8) (message1 : Slice Std.U8)
  (hedge : Array Std.U8 64#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← online.request context message1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let a ← online.approval_statement record key s
    let v ← task.Identity.sign_under me message.APPROVAL a hedge
    ok (some v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [gyre::online::{gyre::member::Member}::approve]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.approve
  (self : member.Member) (record : Array Std.U8 64#usize)
  (context : Slice Std.U8) (message1 : Slice Std.U8) :
  Result (Bool × member.Member)
  := do
  let a ← task.Committee.name self.task.committee
  let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 record a
  if b
  then ok (false, self)
  else
    let o ← online.request context message1
    let o1 ←
      match o with
      | none => ok none
      | some body =>
        do
        let s := alloc.vec.Vec.deref body
        let a1 ← hash.digest message.OF_REQUEST s
        ok (some a1)
    let b1 := core.option.Option.is_some o1
    ok (b1, { self with approved := o1 })

/-- [gyre::online::{gyre::member::Member}::take_share]:
    Source: 'gyre/src/online.rs' -/
def _root_.gyre.online.Member.take_share
  (self : member.Member) (held : task.Held task.Share) :
  Result ((Option (task.Share × (alloc.vec.Vec Std.U8))) × member.Member)
  := do
  let (o, o1) := core.option.Option.take self.stored
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match held with
    | task.Held.Nothing =>
      let (v, v1) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
          self.certificate
      ok (some (val, v), { self with stored := o1, certificate := v1 })
    | task.Held.Whole _ => ok (none, { self with stored := o1 })
    | task.Held.Damaged => ok (none, { self with stored := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o2 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (task.Share × (alloc.vec.Vec Std.U8)) residual
    ok (o2, { self with stored := o1 })

end gyre
