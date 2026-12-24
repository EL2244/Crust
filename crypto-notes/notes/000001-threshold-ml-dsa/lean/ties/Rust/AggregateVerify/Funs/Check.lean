-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.ApiMessage
import Rust.AggregateVerify.Funs.ApiNeed
import Rust.AggregateVerify.Funs.Bytes
import Rust.AggregateVerify.Funs.Domains
import Rust.AggregateVerify.Funs.FormsOneMessage
import Rust.AggregateVerify.Funs.FormsTwoLayer
import Rust.AggregateVerify.Funs.Header
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.Messages
import Rust.AggregateVerify.Funs.Picked
import Rust.AggregateVerify.Funs.PinsFields
import Rust.AggregateVerify.Funs.Signers
import Rust.AggregateVerify.Funs.StatementBuild
import Rust.AggregateVerify.Funs.Systems
import Rust.AggregateVerify.Funs.SystemsSystem
import Rust.AggregateVerify.Funs.TableAccumulator
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiNeed
import Rust.AggregateVerify.Types.ApiRefusal
import Rust.AggregateVerify.Types.Check
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.FormsTwoLayer
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OuterParams
import Rust.AggregateVerify.Types.Pins
import Rust.AggregateVerify.Types.Signers
import Rust.AggregateVerify.Types.Systems
import Rust.AggregateVerify.Types.SystemsSystem
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::salt]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.salt
  (self : header.Header) : Result (Array Std.U64 7#usize) := do
  let a ← header.Header.sigma self
  header.salt_of a

/-- [aggregate_verify::forms::two_layer::proved::{impl core::ops::function::FnOnce<(aggregate_verify::base::Error,), aggregate_verify::api::refusal::Refusal> for aggregate_verify::forms::two_layer::proved::{closure#1}<T0>}::call_once]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.proved.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorRefusal.call_once
  {T0 : Type} (coreopsfunctionFnOnceT0TupleSharedSlicePickedVecArrayU647Inst :
  core.ops.function.FnOnce T0 (Slice forms.two_layer.Picked) (alloc.vec.Vec
  (Array Std.U64 7#usize))) (c : forms.two_layer.proved.closure_1 T0)
  (tupled_args : base.Error) :
  Result api.refusal.Refusal
  := do
  ok (api.refusal.Refusal.Proof tupled_args)

/-- Trait implementation: [aggregate_verify::forms::two_layer::proved::{impl core::ops::function::FnOnce<(aggregate_verify::base::Error,), aggregate_verify::api::refusal::Refusal> for aggregate_verify::forms::two_layer::proved::{closure#1}<T0>}]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[reducible]
def _root_.aggregate_verify.forms.two_layer.proved.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorRefusal
  {T0 : Type} (coreopsfunctionFnOnceT0TupleSharedSlicePickedVecArrayU647Inst :
  core.ops.function.FnOnce T0 (Slice forms.two_layer.Picked) (alloc.vec.Vec
  (Array Std.U64 7#usize))) : core.ops.function.FnOnce
  (forms.two_layer.proved.closure_1 T0) base.Error api.refusal.Refusal := {
  call_once :=
    forms.two_layer.proved.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorRefusal.call_once
    coreopsfunctionFnOnceT0TupleSharedSlicePickedVecArrayU647Inst
}

/-- [aggregate_verify::forms::two_layer::proved::{impl core::ops::function::Fn<(&'_ [aggregate_verify::field::E<4usize>],), core::option::Option<aggregate_verify::field::E<4usize>>> for aggregate_verify::forms::two_layer::proved::{closure}<'_0, '_1, T0>}::call]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.proved.closure.Insts.CoreOpsFunctionFnTupleSharedSliceE4OptionE4.call
  {T0 : Type} (coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst :
  core.ops.function.FnOnce T0 (Slice forms.two_layer.Picked) (alloc.vec.Vec
  (Array Std.U64 7#usize))) (c : forms.two_layer.proved.closure T0)
  (tupled_args : Slice (field.E 4#usize)) :
  Result (Option (field.E 4#usize))
  := do
  let (i, s, i1, s1, s2) := c
  forms.two_layer.table_of i s i1 s1 s2 tupled_args

/-- [aggregate_verify::forms::two_layer::proved::{impl core::ops::function::FnMut<(&'_ [aggregate_verify::field::E<4usize>],), core::option::Option<aggregate_verify::field::E<4usize>>> for aggregate_verify::forms::two_layer::proved::{closure}<'_0, '_1, T0>}::call_mut]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.proved.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceE4OptionE4.call_mut
  {T0 : Type} (coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst :
  core.ops.function.FnOnce T0 (Slice forms.two_layer.Picked) (alloc.vec.Vec
  (Array Std.U64 7#usize))) (state : forms.two_layer.proved.closure T0)
  (args : Slice (field.E 4#usize)) :
  Result ((Option (field.E 4#usize)) × (forms.two_layer.proved.closure T0))
  := do
  let o ←
    forms.two_layer.proved.closure.Insts.CoreOpsFunctionFnTupleSharedSliceE4OptionE4.call
      coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst state args
  ok (o, state)

/-- [aggregate_verify::forms::two_layer::proved::{impl core::ops::function::FnOnce<(&'_ [aggregate_verify::field::E<4usize>],), core::option::Option<aggregate_verify::field::E<4usize>>> for aggregate_verify::forms::two_layer::proved::{closure}<'_0, '_1, T0>}::call_once]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.proved.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceE4OptionE4.call_once
  {T0 : Type} (coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst :
  core.ops.function.FnOnce T0 (Slice forms.two_layer.Picked) (alloc.vec.Vec
  (Array Std.U64 7#usize))) (c : forms.two_layer.proved.closure T0)
  (s : Slice (field.E 4#usize)) :
  Result (Option (field.E 4#usize))
  := do
  let (o, _) ←
    forms.two_layer.proved.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceE4OptionE4.call_mut
      coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst c s
  ok o

/-- Trait implementation: [aggregate_verify::forms::two_layer::proved::{impl core::ops::function::FnOnce<(&'_ [aggregate_verify::field::E<4usize>],), core::option::Option<aggregate_verify::field::E<4usize>>> for aggregate_verify::forms::two_layer::proved::{closure}<'_0, '_1, T0>}]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[reducible]
def _root_.aggregate_verify.forms.two_layer.proved.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceE4OptionE4
  {T0 : Type} (coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst :
  core.ops.function.FnOnce T0 (Slice forms.two_layer.Picked) (alloc.vec.Vec
  (Array Std.U64 7#usize))) : core.ops.function.FnOnce
  (forms.two_layer.proved.closure T0) (Slice (field.E 4#usize)) (Option
  (field.E 4#usize)) := {
  call_once :=
    forms.two_layer.proved.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceE4OptionE4.call_once
    coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst
}

/-- [aggregate_verify::forms::two_layer::proved]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.proved
  {T0 : Type} (coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst :
  core.ops.function.FnOnce T0 (Slice forms.two_layer.Picked) (alloc.vec.Vec
  (Array Std.U64 7#usize))) (p : pins.SystemPin)
  (there : ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
  Std.Usize)))) (c : header.Header) (asked : forms.two_layer.Asked)
  («class» : Std.U8) (entries : Slice forms.two_layer.Entry)
  (words : Slice Std.U8) (digests : T0) :
  Result (core.result.Result Unit api.refusal.Refusal)
  := do
  let (sys, kinds) := there
  let s := alloc.vec.Vec.deref kinds
  let o ← core.slice.Slice.first s
  match o with
  | none => ok (core.result.Result.Err api.refusal.Refusal.Unsupported)
  | some o1 =>
    match o1 with
    | none => ok (core.result.Result.Err api.refusal.Refusal.Unsupported)
    | some kind =>
      let i ← header.Header.impl.ln c
      let ln ← lift (core.convert.num.FromUsizeU8.from i)
      let i1 ← header.Header.impl.lc c
      let i2 ← header.Header.impl.ln c
      let i3 ← i1 - i2
      let height ← lift (core.convert.num.FromUsizeU8.from i3)
      let i4 := Slice.len entries
      let i5 ← 1#usize <<< ln
      let i6 ← i5 / 64#usize
      let i7 ← height + i6
      let i8 ← forms.two_layer.HW
      let i9 ← i7 + i8
      let stated ← i4 * i9
      let i10 := alloc.vec.Vec.len sys.params
      let fits : Bool ←
        if kind < i10
        then
          do
          let p1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              outer.params.Params) sys.params kind
          ok (p1.payload = stated)
        else ok false
      let r ← base.demand fits api.refusal.Refusal.Unsupported
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i11 ← header.Header.impl.ln c
        let cols ← table.accumulator.columns i11
        let i12 ← table.accumulator.words cols
        let i13 ← i12 - 1#usize
        let r1 ← bytes.acc_and_proof words 1#usize i13
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (acc, proof) := val
          let r2 ← forms.two_layer.Asked.picked_lists asked c entries
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (picked_lists, of) := val1
            let s1 := alloc.vec.Vec.deref picked_lists
            let digests1 ←
              coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst.call_once
                digests s1
            let s2 := alloc.vec.Vec.deref of
            let s3 := alloc.vec.Vec.deref digests1
            let r3 ← forms.two_layer.payload_of c entries s2 s3 stated
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let salt ← header.Header.salt c
              let s4 := alloc.vec.Vec.deref acc
              let acc1 ← table.accumulator.expand_at sys.stack cols s4
              let s5 ← pins.fields.Pin.key p.pin
              let s6 ← header.Header.root c
              let s7 ← lift (Array.to_slice salt)
              let s8 := alloc.vec.Vec.deref acc1
              let s9 := alloc.vec.Vec.deref val2
              let i14 ← domains.OUTER_LEVEL
              let stmt ← statement.build.statement 4#usize i14 s5 s6 s7 s8 s9
              let i15 ← header.Header.id_ref c
              let a ← header.Id.words i15
              let s10 := alloc.vec.Vec.deref stmt
              let v ← header.Header.impl.version c
              let spare ← header.Version.spare v
              let picked_lists1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
                  forms.two_layer.Picked) picked_lists ()
              let of1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
                  Std.Usize) of ()
              let s11 := alloc.vec.Vec.deref proof
              let r4 ←
                systems.system.System4.check_with_accumulator
                  (forms.two_layer.proved.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceE4OptionE4
                  coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst)
                  sys kind { «class», id := a, ty := 0#u32, stmt := s10 } s11
                  (spare, sys.stack, ln, picked_lists1, of1)
              core.result.Result.map_err
                (forms.two_layer.proved.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorRefusal
                coreopsfunctionFnOnceT0TupleShared0SlicePickedVecArrayU647Inst)
                r4 ()
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame api.refusal.Refusal) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame api.refusal.Refusal) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame api.refusal.Refusal) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame api.refusal.Refusal) residual

/-- [aggregate_verify::forms::one_message::weight_met]: loop body 0:
    Source: 'aggregate/verify/src/forms/one_message.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.one_message.weight_met_loop.body
  (c : header.Header) (bits : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weight)
  | some i =>
    let i1 ← i / 64#usize
    let i2 ← Slice.index_usize bits i1
    let i3 ← i % 64#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u64)
    if i5 = 1#u64
    then
      let i6 ← header.Header.weight c i
      let weight1 ← weight + i6
      ok (cont (iter1, weight1))
    else ok (cont (iter1, weight))

/-- [aggregate_verify::forms::one_message::weight_met]: loop 0:
    Source: 'aggregate/verify/src/forms/one_message.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.one_message.weight_met_loop
  (iter : core.ops.range.Range Std.Usize) (c : header.Header)
  (bits : Slice Std.U64) (weight : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, weight1) => forms.one_message.weight_met_loop.body c bits
      iter1 weight1)
    (iter, weight)

/-- [aggregate_verify::forms::one_message::weight_met]:
    Source: 'aggregate/verify/src/forms/one_message.rs' -/
def _root_.aggregate_verify.forms.one_message.weight_met
  (c : header.Header) (bits : Slice Std.U64) (need : api.need.Need) :
  Result (core.result.Result Std.U64 api.refusal.Refusal)
  := do
  let i ← header.Header.impl.n c
  let i1 ← lift (UScalar.cast .Usize i)
  let weight ←
    forms.one_message.weight_met_loop { start := 0#usize, «end» := i1 } c bits
      0#u64
  let i2 ← header.Header.impl.total c
  let b ← api.need.Need.met need weight i2
  if b
  then ok (core.result.Result.Ok weight)
  else ok (core.result.Result.Err api.refusal.Refusal.BelowNeed)

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Asked<'a>}::covered]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.Asked.covered
  (self : forms.two_layer.Asked) (c : header.Header)
  (entries : Slice forms.two_layer.Entry) :
  Result (core.result.Result (alloc.vec.Vec signers.Signers)
    api.refusal.Refusal)
  := do
  let count ←
    match self with
    | forms.two_layer.Asked.One _ _ => ok 1#usize
    | forms.two_layer.Asked.PairLists all => ok (Slice.len all)
  let b ← forms.two_layer.lists_below entries count
  let r ← base.demand b api.refusal.Refusal.Cover
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self with
    | forms.two_layer.Asked.One m need =>
      let bits ← forms.two_layer.union c entries none
      let s := alloc.vec.Vec.deref bits
      let r1 ← forms.one_message.weight_met c s need
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← header.Header.impl.id c
        let i1 ← header.Header.impl.total c
        let s1 ←
          signers.Signers.new api.message.Message.Insts.CoreConvertAsRefMessage
            i m bits val i1
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ s1 ] : Array
            signers.Signers 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (core.result.Result.Ok ret)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec signers.Signers) (core.convert.FromSame
          api.refusal.Refusal) residual
    | forms.two_layer.Asked.PairLists all =>
      forms.two_layer.lists_covered c entries all
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec signers.Signers) (core.convert.FromSame
      api.refusal.Refusal) residual

/-- [aggregate_verify::forms::two_layer::verify_with]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.verify_with
  {T0 : Type} {T1 : Type} (systemsSourceInst : systems.Source T0)
  (coreopsfunctionFnOnceT1TupleShared0SlicePickedVecArrayU647Inst :
  core.ops.function.FnOnce T1 (Slice forms.two_layer.Picked) (alloc.vec.Vec
  (Array Std.U64 7#usize))) (entry : header.Version) (s : T0)
  (c : header.Header) (asked : forms.two_layer.Asked) (b : Slice Std.U8)
  (digests : T1) :
  Result (core.result.Result (alloc.vec.Vec signers.Signers)
    api.refusal.Refusal)
  := do
  let v ← header.Header.impl.version c
  let b1 ← header.Version.Insts.CoreCmpPartialEqVersion.eq v entry
  let r ← base.demand b1 api.refusal.Refusal.Unsupported
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let max_len ← systems.max_len_in systemsSourceInst s c
    if max_len = 0#usize
    then ok (core.result.Result.Err api.refusal.Refusal.Unsupported)
    else
      let b2 ← forms.two_layer.Asked.valid asked c
      if b2
      then
        let i := Slice.len b
        if i > max_len
        then ok (core.result.Result.Err api.refusal.Refusal.Length)
        else
          let o ← core.slice.Slice.split_first b
          let r1 ← core.option.Option.ok_or o api.refusal.Refusal.Length
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue p =>
            let («class», rest) := p
            let o1 ← forms.two_layer.proofs_of c «class»
            let r2 ←
              core.option.Option.ok_or o1 (api.refusal.Refusal.Proof
                (base.Error.Check base.Check.SystemByte))
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let i1 ← forms.two_layer.head c «class»
              let len ← i1 - 1#usize
              let i2 := Slice.len rest
              if i2 < len
              then ok (core.result.Result.Err api.refusal.Refusal.Length)
              else
                let i3 := Slice.len rest
                let i4 ← i3 - len
                let b3 ← core.num.Usize.is_multiple_of i4 8#usize
                if b3
                then
                  let (entries, words) ← core.slice.Slice.split_at rest len
                  let i5 ← forms.two_layer.bitmap_bytes c
                  let i6 ← 1#usize + i5
                  let r3 ← forms.two_layer.read_entries c entries val i6
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let s1 := alloc.vec.Vec.deref val1
                    let r4 ← forms.two_layer.Asked.covered asked c s1
                    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                    match cf4 with
                    | core.ops.control_flow.ControlFlow.Continue val2 =>
                      let r5 ←
                        forms.one_message.named systemsSourceInst s c «class»
                      match r5 with
                      | core.result.Result.Ok p1 =>
                        let (p2, there) := p1
                        let s2 := alloc.vec.Vec.deref val1
                        let r6 ←
                          forms.two_layer.proved
                            coreopsfunctionFnOnceT1TupleShared0SlicePickedVecArrayU647Inst
                            p2 there c asked «class» s2 words digests
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          ok (core.result.Result.Ok val2)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec signers.Signers)
                            (core.convert.FromSame api.refusal.Refusal)
                            residual
                      | core.result.Result.Err _ =>
                        ok (core.result.Result.Err
                          api.refusal.Refusal.Unsupported)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec signers.Signers) (core.convert.FromSame
                        api.refusal.Refusal) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec signers.Signers) (core.convert.FromSame
                      api.refusal.Refusal) residual
                else ok (core.result.Result.Err api.refusal.Refusal.Length)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec signers.Signers) (core.convert.FromSame
                api.refusal.Refusal) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec signers.Signers) (core.convert.FromSame
              api.refusal.Refusal) residual
      else ok (core.result.Result.Err api.refusal.Refusal.Unsupported)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec signers.Signers) (core.convert.FromSame
      api.refusal.Refusal) residual

/-- [aggregate_verify::forms::two_layer::verify_as::{impl core::ops::function::FnOnce<(&'_ [aggregate_verify::forms::two_layer::Picked],), alloc::vec::Vec<[u64; 7usize]>> for aggregate_verify::forms::two_layer::verify_as::{closure}<'_0, T0>}::call_once]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.verify_as.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlicePickedVecArrayU647.call_once
  {T0 : Type} (systemsSourceInst : systems.Source T0)
  (c : forms.two_layer.verify_as.closure T0)
  (tupled_args : Slice forms.two_layer.Picked) :
  Result (alloc.vec.Vec (Array Std.U64 7#usize))
  := do
  let a ← header.Header.salt c
  let o ←
    messages.digests forms.two_layer.Picked.Insts.CoreBorrowBorrowMessageList a
      tupled_args
  match o with
  | none => ok (alloc.vec.Vec.new (Array Std.U64 7#usize))
  | some digests => ok digests

/-- Trait implementation: [aggregate_verify::forms::two_layer::verify_as::{impl core::ops::function::FnOnce<(&'_ [aggregate_verify::forms::two_layer::Picked],), alloc::vec::Vec<[u64; 7usize]>> for aggregate_verify::forms::two_layer::verify_as::{closure}<'_0, T0>}]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[reducible]
def _root_.aggregate_verify.forms.two_layer.verify_as.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlicePickedVecArrayU647
  {T0 : Type} (systemsSourceInst : systems.Source T0) :
  core.ops.function.FnOnce (forms.two_layer.verify_as.closure T0) (Slice
  forms.two_layer.Picked) (alloc.vec.Vec (Array Std.U64 7#usize)) := {
  call_once :=
    forms.two_layer.verify_as.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlicePickedVecArrayU647.call_once
    systemsSourceInst
}

/-- [aggregate_verify::forms::two_layer::verify_as]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.verify_as
  {T0 : Type} (systemsSourceInst : systems.Source T0) (entry : header.Version)
  (s : T0) (c : header.Header) (asked : forms.two_layer.Asked)
  (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec signers.Signers)
    api.refusal.Refusal)
  := do
  forms.two_layer.verify_with systemsSourceInst
    (forms.two_layer.verify_as.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlicePickedVecArrayU647
    systemsSourceInst) entry s c asked b c

end aggregate_verify
