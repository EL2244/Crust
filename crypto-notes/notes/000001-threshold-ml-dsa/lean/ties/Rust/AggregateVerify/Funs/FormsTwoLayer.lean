-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.ApiNeed
import Rust.AggregateVerify.Funs.Bytes
import Rust.AggregateVerify.Funs.Header
import Rust.AggregateVerify.Funs.Keccak
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.Messages
import Rust.AggregateVerify.Funs.PairList
import Rust.AggregateVerify.Funs.Picked
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiRefusal
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.FormsTwoLayer
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.Layout
import Rust.AggregateVerify.Types.OuterParams
import Rust.AggregateVerify.Types.PairList
import Rust.AggregateVerify.Types.Signers
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::forms::two_layer::MOST]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.forms.two_layer.MOST : Std.Usize := 4#usize

/-- [aggregate_verify::forms::two_layer::above]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.above_loop.body
  (kinds : Slice outer.params.Params) (ln : Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let p ← Slice.index_usize kinds i
    let i1 ← base.Layout.top p.lay
    let i2 ← 1#u64 <<< p.lay.sl
    let i3 ← lift (core.num.U64.saturating_sub i1 i2)
    let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdU8 ln 32#u8
    let i5 ← i3 >>> i4
    let i6 ← lift (UScalar.cast .U64 forms.two_layer.MOST)
    if i5 < i6
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_verify::forms::two_layer::above]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.above_loop
  (iter : core.ops.range.Range Std.Usize) (kinds : Slice outer.params.Params)
  (ln : Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => forms.two_layer.above_loop.body kinds ln iter1)
    iter

/-- [aggregate_verify::forms::two_layer::above]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.above
  (kinds : Slice outer.params.Params) (ln : Std.U8) : Result Bool := do
  let i := Slice.len kinds
  forms.two_layer.above_loop { start := 0#usize, «end» := i } kinds ln

/-- [aggregate_verify::forms::two_layer::bitmap_bytes]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.bitmap_bytes (c : header.Header) : Result Std.Usize := do
  let i ← header.Header.keys_a_shard c
  let i1 ← header.Header.impl.n c
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 i i1
  let i3 ← core.num.U32.div_ceil i2 8#u32
  ok (UScalar.cast .Usize i3)

/-- [aggregate_verify::forms::two_layer::proofs_of]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.proofs_of
  (c : header.Header) («class» : Std.U8) : Result (Option Std.Usize) := do
  let v ← header.Header.impl.version c
  let b ←
    header.Version.Insts.CoreCmpPartialEqVersion.eq v header.Version.Module
  let i ← header.Header.impl.lc c
  let (one, four) ←
    if b
    then
      match i with
      | 8#uscalar => ok (16#u8, 20#u8)
      | 10#uscalar => ok (24#u8, 28#u8)
      | _ => ok (48#u8, 52#u8)
    else
      match i with
      | 8#uscalar => ok (17#u8, 21#u8)
      | 10#uscalar => ok (113#u8, 117#u8)
      | _ => ok (25#u8, 121#u8)
  if «class» = one
  then ok (some 1#usize)
  else
    let i1 ← one + 2#u8
    if «class» = i1
    then ok (some 1#usize)
    else
      if «class» = four
      then ok (some forms.two_layer.MOST)
      else
        let i2 ← four + 2#u8
        if «class» = i2
        then ok (some forms.two_layer.MOST)
        else ok none

/-- [aggregate_verify::forms::two_layer::head]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.head
  (c : header.Header) («class» : Std.U8) : Result Std.Usize := do
  let o ← forms.two_layer.proofs_of c «class»
  let i ← lift (core.option.Option.unwrap_or o forms.two_layer.MOST)
  let i1 ← forms.two_layer.bitmap_bytes c
  let i2 ← 1#usize + i1
  let i3 ← i * i2
  1#usize + i3

/-- [aggregate_verify::forms::two_layer::table_of]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.table_of
  (spare : Std.Usize) (stack : layout.Stack) (ln : Std.Usize)
  (picked_lists : Slice forms.two_layer.Picked) (of : Slice Std.Usize)
  (point : Slice (field.E 4#usize)) :
  Result (Option (field.E 4#usize))
  := do
  messages.table_with forms.two_layer.Picked.Insts.CoreBorrowBorrowMessageList
    spare stack ln picked_lists of point

/-- [aggregate_verify::forms::two_layer::put_indices]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.put_indices_loop.body
  (first : Std.U32) (out : alloc.vec.Vec Std.U32) (rest : Std.U64) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × Std.U64) (alloc.vec.Vec
    Std.U32))
  := do
  if rest != 0#u64
  then
    let i ← core.num.U64.trailing_zeros rest
    let i1 ← first + i
    let out1 ← alloc.vec.Vec.push out i1
    let i2 ← rest - 1#u64
    let rest1 ← lift (rest &&& i2)
    ok (cont (out1, rest1))
  else ok (done out)

/-- [aggregate_verify::forms::two_layer::put_indices]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.put_indices_loop
  (first : Std.U32) (out : alloc.vec.Vec Std.U32) (rest : Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (out1, rest1) => forms.two_layer.put_indices_loop.body first out1
      rest1)
    (out, rest)

/-- [aggregate_verify::forms::two_layer::put_indices]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[reducible]
def _root_.aggregate_verify.forms.two_layer.put_indices
  (word : Std.U64) (first : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  forms.two_layer.put_indices_loop first out word

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::indices]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.Entry.indices_loop.body
  (v : alloc.vec.Vec Std.U64) (first : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v j
    let i1 ← lift (UScalar.cast .U32 j)
    let i2 ← 64#u32 * i1
    let i3 ← first + i2
    let out1 ← forms.two_layer.put_indices i i3 out
    ok (cont (iter1, out1))

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::indices]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.Entry.indices_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (first : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => forms.two_layer.Entry.indices_loop.body v first iter1
      out1)
    (iter, out)

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::indices]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.Entry.indices
  (self : forms.two_layer.Entry) (c : header.Header) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← lift (core.convert.num.FromU32U8.from self.shard)
  let i1 ← header.Header.keys_a_shard c
  let first ← i * i1
  let out := alloc.vec.Vec.with_capacity Std.U32 self.count
  let i2 := alloc.vec.Vec.len self.bits
  forms.two_layer.Entry.indices_loop { start := 0#usize, «end» := i2 }
    self.bits first out

/-- [aggregate_verify::forms::two_layer::picked_in]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.picked_in
  (all : Slice pair_list.PairList) (c : header.Header)
  (e : forms.two_layer.Entry) :
  Result (Option forms.two_layer.Picked)
  := do
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
      pair_list.PairList) all e.pair_list
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let indices ← forms.two_layer.Entry.indices e c
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U32)
        indices ()
    let s1 ← pair_list.PairList.indices val
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 s s1
    if b
    then
      let pl ← pair_list.PairList.Insts.CoreCloneClone.clone val
      ok (some (forms.two_layer.Picked.Whole pl))
    else
      let ml ← pair_list.PairList.messages val
      let s2 := alloc.vec.Vec.deref indices
      let o1 ← pair_list.PairList.places val s2
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s3 := alloc.vec.Vec.deref val1
        let o2 ← messages.MessageList.picked ml s3
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (some (forms.two_layer.Picked.Own val2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            forms.two_layer.Picked residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          forms.two_layer.Picked residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      forms.two_layer.Picked residual

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Asked<'a>}::picked_for]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.Asked.picked_for
  (self : forms.two_layer.Asked) (c : header.Header)
  (e : forms.two_layer.Entry) :
  Result (Option forms.two_layer.Picked)
  := do
  match self with
  | forms.two_layer.Asked.One m _ =>
    let ml ← messages.MessageList.one m e.count
    ok (some (forms.two_layer.Picked.Own ml))
  | forms.two_layer.Asked.PairLists all => forms.two_layer.picked_in all c e

/-- [aggregate_verify::forms::two_layer::{impl core::cmp::PartialEq<aggregate_verify::forms::two_layer::Entry> for aggregate_verify::forms::two_layer::Entry}::eq]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.Entry.Insts.CoreCmpPartialEqEntry.eq
  (self : forms.two_layer.Entry) (other : forms.two_layer.Entry) :
  Result Bool
  := do
  if self.shard = other.shard
  then
    if self.pair_list = other.pair_list
    then
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64 self.bits
          other.bits
      if b
      then ok (self.count = other.count)
      else ok false
    else ok false
  else ok false

/-- [aggregate_verify::forms::two_layer::earlier]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.earlier_loop.body
  (entries : Slice forms.two_layer.Entry) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some j =>
    let e ← Slice.index_usize entries j
    let e1 ← Slice.index_usize entries i
    let b ← forms.two_layer.Entry.Insts.CoreCmpPartialEqEntry.eq e e1
    if b
    then ok (done o)
    else ok (cont iter1)

/-- [aggregate_verify::forms::two_layer::earlier]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.earlier_loop
  (iter : core.ops.range.Range Std.Usize)
  (entries : Slice forms.two_layer.Entry) (i : Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => forms.two_layer.earlier_loop.body entries i iter1)
    iter

/-- [aggregate_verify::forms::two_layer::earlier]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[reducible]
def _root_.aggregate_verify.forms.two_layer.earlier
  (entries : Slice forms.two_layer.Entry) (i : Std.Usize) :
  Result (Option Std.Usize)
  := do
  forms.two_layer.earlier_loop { start := 0#usize, «end» := i } entries i

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Asked<'a>}::picked_lists]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.Asked.picked_lists_loop.body
  (self : forms.two_layer.Asked) (c : header.Header)
  (entries : Slice forms.two_layer.Entry)
  (iter : core.ops.range.Range Std.Usize)
  (picked_lists : alloc.vec.Vec forms.two_layer.Picked)
  (of : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    forms.two_layer.Picked) × (alloc.vec.Vec Std.Usize)) (core.result.Result
    ((alloc.vec.Vec forms.two_layer.Picked) × (alloc.vec.Vec Std.Usize))
    api.refusal.Refusal))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (picked_lists, of)))
  | some i =>
    let o1 ← forms.two_layer.earlier entries i
    match o1 with
    | none =>
      let i1 := alloc.vec.Vec.len picked_lists
      let of1 ← alloc.vec.Vec.push of i1
      let e ← Slice.index_usize entries i
      let o2 ← forms.two_layer.Asked.picked_for self c e
      let r ← core.option.Option.ok_or o2 api.refusal.Refusal.Cover
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let picked_lists1 ← alloc.vec.Vec.push picked_lists val
        ok (cont (iter1, picked_lists1, of1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec forms.two_layer.Picked) × (alloc.vec.Vec
            Std.Usize)) (core.convert.FromSame api.refusal.Refusal) residual
        ok (done r1)
    | some j =>
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          of j
      let of1 ← alloc.vec.Vec.push of i1
      ok (cont (iter1, picked_lists, of1))

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Asked<'a>}::picked_lists]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.Asked.picked_lists_loop
  (iter : core.ops.range.Range Std.Usize) (self : forms.two_layer.Asked)
  (c : header.Header) (entries : Slice forms.two_layer.Entry)
  (picked_lists : alloc.vec.Vec forms.two_layer.Picked)
  (of : alloc.vec.Vec Std.Usize) :
  Result (core.result.Result ((alloc.vec.Vec forms.two_layer.Picked) ×
    (alloc.vec.Vec Std.Usize)) api.refusal.Refusal)
  := do
  loop
    (fun (iter1, picked_lists1, of1) =>
      forms.two_layer.Asked.picked_lists_loop.body self c entries iter1
      picked_lists1 of1)
    (iter, picked_lists, of)

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Asked<'a>}::picked_lists]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.Asked.picked_lists
  (self : forms.two_layer.Asked) (c : header.Header)
  (entries : Slice forms.two_layer.Entry) :
  Result (core.result.Result ((alloc.vec.Vec forms.two_layer.Picked) ×
    (alloc.vec.Vec Std.Usize)) api.refusal.Refusal)
  := do
  let i := Slice.len entries
  forms.two_layer.Asked.picked_lists_loop { start := 0#usize, «end» := i } self
    c entries (alloc.vec.Vec.new forms.two_layer.Picked) (alloc.vec.Vec.new
    Std.Usize)

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::put_digits]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.Entry.put_digits_loop.body
  (self : forms.two_layer.Entry) (iter : core.ops.range.Range Std.U8)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × (alloc.vec.Vec Std.U64))
    (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← self.shard >>> l
    let i1 ← lift (i &&& 1#u8)
    let i2 ← lift (core.convert.num.FromU64U8.from i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::put_digits]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.Entry.put_digits_loop
  (iter : core.ops.range.Range Std.U8) (self : forms.two_layer.Entry)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => forms.two_layer.Entry.put_digits_loop.body self iter1
      out1)
    (iter, out)

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::put_digits]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.Entry.put_digits
  (self : forms.two_layer.Entry) (c : header.Header)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← header.Header.impl.lc c
  let i1 ← header.Header.impl.ln c
  let i2 ← i - i1
  forms.two_layer.Entry.put_digits_loop { start := 0#u8, «end» := i2 } self out

/-- [aggregate_verify::forms::two_layer::payload_of]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.payload_of_loop.body
  (c : header.Header) (entries : Slice forms.two_layer.Entry)
  (of : Slice Std.Usize) (digests : Slice (Array Std.U64 7#usize))
  (iter : core.ops.range.Range Std.Usize) (payload : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (core.result.Result (alloc.vec.Vec Std.U64) api.refusal.Refusal))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok payload))
  | some i =>
    let e ← Slice.index_usize entries i
    let payload1 ← forms.two_layer.Entry.put_digits e c payload
    let e1 ← Slice.index_usize entries i
    let s := alloc.vec.Vec.deref e1.bits
    let payload2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU64 payload1 s
    let i1 ← Slice.index_usize of i
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 7#usize)) digests i1
    let r ← core.option.Option.ok_or o1 api.refusal.Refusal.Unsupported
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ← lift (Array.to_slice val)
      let payload3 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 payload2 s1
      ok (cont (iter1, payload3))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U64) (core.convert.FromSame api.refusal.Refusal)
          residual
      ok (done r1)

/-- [aggregate_verify::forms::two_layer::payload_of]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.payload_of_loop
  (iter : core.ops.range.Range Std.Usize) (c : header.Header)
  (entries : Slice forms.two_layer.Entry) (of : Slice Std.Usize)
  (digests : Slice (Array Std.U64 7#usize)) (payload : alloc.vec.Vec Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) api.refusal.Refusal)
  := do
  loop
    (fun (iter1, payload1) => forms.two_layer.payload_of_loop.body c entries of
      digests iter1 payload1)
    (iter, payload)

/-- [aggregate_verify::forms::two_layer::payload_of]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.payload_of
  (c : header.Header) (entries : Slice forms.two_layer.Entry)
  (of : Slice Std.Usize) (digests : Slice (Array Std.U64 7#usize))
  (stated : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) api.refusal.Refusal)
  := do
  let payload := alloc.vec.Vec.with_capacity Std.U64 stated
  let i := Slice.len entries
  forms.two_layer.payload_of_loop { start := 0#usize, «end» := i } c entries of
    digests payload

/-- [aggregate_verify::forms::two_layer::HW]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.forms.two_layer.HW : Result Std.Usize := shake.hw 4#usize

/-- [aggregate_verify::forms::two_layer::weight_of]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.weight_of_loop.body
  (c : header.Header) (indices : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weight)
  | some k =>
    let i ← Slice.index_usize indices k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← header.Header.weight c i1
    let weight1 ← weight + i2
    ok (cont (iter1, weight1))

/-- [aggregate_verify::forms::two_layer::weight_of]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.weight_of_loop
  (iter : core.ops.range.Range Std.Usize) (c : header.Header)
  (indices : Slice Std.U32) (weight : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, weight1) => forms.two_layer.weight_of_loop.body c indices
      iter1 weight1)
    (iter, weight)

/-- [aggregate_verify::forms::two_layer::weight_of]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.weight_of
  (c : header.Header) (indices : Slice Std.U32) : Result Std.U64 := do
  let i := Slice.len indices
  forms.two_layer.weight_of_loop { start := 0#usize, «end» := i } c indices
    0#u64

/-- [aggregate_verify::forms::two_layer::within]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.within_loop.body
  (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← lift (~~~ i2)
    let i4 ← lift (i1 &&& i3)
    if i4 != 0#u64
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_verify::forms::two_layer::within]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.within_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) :
  Result Bool
  := do
  loop
    (fun iter1 => forms.two_layer.within_loop.body x y iter1)
    iter

/-- [aggregate_verify::forms::two_layer::within]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.within
  (x : Slice Std.U64) (y : Slice Std.U64) : Result Bool := do
  let i := Slice.len x
  forms.two_layer.within_loop { start := 0#usize, «end» := i } x y

/-- [aggregate_verify::forms::two_layer::bits_of]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.bits_of_loop.body
  (indices : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some k =>
    let i ← Slice.index_usize indices k
    let i1 ← i % 64#u32
    let i2 ← 1#u64 <<< i1
    let i3 ← Slice.index_usize indices k
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← i4 / 64#usize
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        bits i5
    let i7 ← lift (i6 ||| i2)
    let bits1 := index_mut_back i7
    ok (cont (iter1, bits1))

/-- [aggregate_verify::forms::two_layer::bits_of]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.bits_of_loop
  (iter : core.ops.range.Range Std.Usize) (indices : Slice Std.U32)
  (bits : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, bits1) => forms.two_layer.bits_of_loop.body indices iter1
      bits1)
    (iter, bits)

/-- [aggregate_verify::forms::two_layer::bits_of]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.bits_of
  (indices : Slice Std.U32) (words : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let bits ← alloc.vec.from_elem core.clone.CloneU64 0#u64 words
  let i := Slice.len indices
  forms.two_layer.bits_of_loop { start := 0#usize, «end» := i } indices bits

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::add_to]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.Entry.add_to_loop.body
  (self : forms.two_layer.Entry) (full : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.bits i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let byte ← lift (i5 &&& 255#u64)
    let i6 ← lift (core.convert.num.FromUsizeU8.from self.shard)
    let i7 ← i6 * full
    let «at» ← i7 + i
    let i8 ← «at» / 8#usize
    let i9 := Slice.len bits
    if i8 < i9
    then
      let i10 ← «at» % 8#usize
      let i11 ← 8#usize * i10
      let i12 ← byte <<< i11
      let i13 ← «at» / 8#usize
      let i14 ← Slice.index_usize bits i13
      let i15 ← lift (i14 ||| i12)
      let s ← Slice.update bits i13 i15
      ok (cont (iter1, s))
    else ok (cont (iter1, bits))

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::add_to]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.Entry.add_to_loop
  (iter : core.ops.range.Range Std.Usize) (self : forms.two_layer.Entry)
  (bits : Slice Std.U64) (full : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, bits1) => forms.two_layer.Entry.add_to_loop.body self full
      iter1 bits1)
    (iter, bits)

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::add_to]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[reducible]
def _root_.aggregate_verify.forms.two_layer.Entry.add_to
  (self : forms.two_layer.Entry) (bits : Slice Std.U64) (full : Std.Usize) :
  Result (Slice Std.U64)
  := do
  forms.two_layer.Entry.add_to_loop { start := 0#usize, «end» := full } self
    bits full

/-- [aggregate_verify::forms::two_layer::union]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.union_loop.body
  (entries : Slice forms.two_layer.Entry) (pair_list1 : Option Std.Usize)
  (full : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let taken : Bool ←
      match pair_list1 with
      | none => ok true
      | some r => do
                  let e ← Slice.index_usize entries i
                  ok (e.pair_list = r)
    if taken
    then
      let e ← Slice.index_usize entries i
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bits)
      let s1 ← forms.two_layer.Entry.add_to e s full
      let bits1 := deref_mut_back s1
      ok (cont (iter1, bits1))
    else ok (cont (iter1, bits))

/-- [aggregate_verify::forms::two_layer::union]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.union_loop
  (iter : core.ops.range.Range Std.Usize)
  (entries : Slice forms.two_layer.Entry) (pair_list1 : Option Std.Usize)
  (bits : alloc.vec.Vec Std.U64) (full : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, bits1) => forms.two_layer.union_loop.body entries pair_list1
      full iter1 bits1)
    (iter, bits)

/-- [aggregate_verify::forms::two_layer::union]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.union
  (c : header.Header) (entries : Slice forms.two_layer.Entry)
  (pair_list1 : Option Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← header.Header.impl.lc c
  let i1 ← 1#usize <<< i
  let i2 ← i1 / 64#usize
  let bits ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 ← header.Header.keys_a_shard c
  let i4 ← lift (UScalar.cast .Usize i3)
  let full ← i4 / 8#usize
  let i5 := Slice.len entries
  forms.two_layer.union_loop { start := 0#usize, «end» := i5 } entries
    pair_list1 bits full

/-- [aggregate_verify::forms::two_layer::list_covered]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.list_covered
  (c : header.Header) (entries : Slice forms.two_layer.Entry) (r : Std.Usize)
  (pair_list1 : pair_list.PairList) :
  Result (core.result.Result signers.Signers api.refusal.Refusal)
  := do
  let named ← forms.two_layer.union c entries (some r)
  let s ← pair_list.PairList.indices pair_list1
  let i := alloc.vec.Vec.len named
  let bits ← forms.two_layer.bits_of s i
  let s1 := alloc.vec.Vec.deref bits
  let s2 := alloc.vec.Vec.deref named
  let b ← forms.two_layer.within s1 s2
  let r1 ← base.demand b api.refusal.Refusal.Cover
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s3 := alloc.vec.Vec.deref named
    let s4 := alloc.vec.Vec.deref bits
    let b1 ← forms.two_layer.within s3 s4
    let r2 ← base.demand b1 api.refusal.Refusal.Cover
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s5 ← pair_list.PairList.indices pair_list1
      let weight ← forms.two_layer.weight_of c s5
      let i1 ← header.Header.impl.id c
      let i2 ← header.Header.impl.total c
      let s6 ← signers.Signers.of_pair_list i1 pair_list1 bits weight i2
      ok (core.result.Result.Ok s6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signers.Signers (core.convert.FromSame api.refusal.Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signers.Signers (core.convert.FromSame api.refusal.Refusal) residual

/-- [aggregate_verify::forms::two_layer::lists_covered]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.lists_covered_loop.body
  (c : header.Header) (entries : Slice forms.two_layer.Entry)
  (all : Slice pair_list.PairList) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec signers.Signers) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    signers.Signers)) (core.result.Result (alloc.vec.Vec signers.Signers)
    api.refusal.Refusal))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some r =>
    let pl ← Slice.index_usize all r
    let r1 ← forms.two_layer.list_covered c entries r pl
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec signers.Signers) (core.convert.FromSame
          api.refusal.Refusal) residual
      ok (done r2)

/-- [aggregate_verify::forms::two_layer::lists_covered]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.lists_covered_loop
  (iter : core.ops.range.Range Std.Usize) (c : header.Header)
  (entries : Slice forms.two_layer.Entry) (all : Slice pair_list.PairList)
  (out : alloc.vec.Vec signers.Signers) :
  Result (core.result.Result (alloc.vec.Vec signers.Signers)
    api.refusal.Refusal)
  := do
  loop
    (fun (iter1, out1) => forms.two_layer.lists_covered_loop.body c entries all
      iter1 out1)
    (iter, out)

/-- [aggregate_verify::forms::two_layer::lists_covered]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.lists_covered
  (c : header.Header) (entries : Slice forms.two_layer.Entry)
  (all : Slice pair_list.PairList) :
  Result (core.result.Result (alloc.vec.Vec signers.Signers)
    api.refusal.Refusal)
  := do
  let i := Slice.len all
  let out := alloc.vec.Vec.with_capacity signers.Signers i
  let i1 := Slice.len all
  forms.two_layer.lists_covered_loop { start := 0#usize, «end» := i1 } c
    entries all out

/-- [aggregate_verify::forms::two_layer::lists_below]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.lists_below_loop.body
  (entries : Slice forms.two_layer.Entry) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let e ← Slice.index_usize entries i
    if e.pair_list >= count
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_verify::forms::two_layer::lists_below]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.lists_below_loop
  (iter : core.ops.range.Range Std.Usize)
  (entries : Slice forms.two_layer.Entry) (count : Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => forms.two_layer.lists_below_loop.body entries count iter1)
    iter

/-- [aggregate_verify::forms::two_layer::lists_below]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.lists_below
  (entries : Slice forms.two_layer.Entry) (count : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len entries
  forms.two_layer.lists_below_loop { start := 0#usize, «end» := i } entries
    count

/-- [aggregate_verify::forms::two_layer::indices_below]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.indices_below_loop.body
  (all : Slice pair_list.PairList) (n : Std.U32)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some r =>
    let pl ← Slice.index_usize all r
    let s ← pair_list.PairList.indices pl
    let o1 ← core.slice.Slice.last s
    match o1 with
    | none => ok (cont iter1)
    | some last => if last >= n
                   then ok (done false)
                   else ok (cont iter1)

/-- [aggregate_verify::forms::two_layer::indices_below]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.indices_below_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice pair_list.PairList)
  (n : Std.U32) :
  Result Bool
  := do
  loop
    (fun iter1 => forms.two_layer.indices_below_loop.body all n iter1)
    iter

/-- [aggregate_verify::forms::two_layer::indices_below]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.indices_below
  (all : Slice pair_list.PairList) (n : Std.U32) : Result Bool := do
  let i := Slice.len all
  forms.two_layer.indices_below_loop { start := 0#usize, «end» := i } all n

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Asked<'a>}::valid]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.Asked.valid
  (self : forms.two_layer.Asked) (c : header.Header) : Result Bool := do
  match self with
  | forms.two_layer.Asked.One _ need => api.need.Need.valid need
  | forms.two_layer.Asked.PairLists all =>
    let i := Slice.len all
    if 1#usize <= i
    then
      let i1 := Slice.len all
      if i1 <= forms.two_layer.MOST
      then let i2 ← header.Header.impl.n c
           forms.two_layer.indices_below all i2
      else ok false
    else ok false

/-- [aggregate_verify::forms::two_layer::{aggregate_verify::forms::two_layer::Entry}::read]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.Entry.read
  (c : header.Header) (b : Slice Std.U8) :
  Result (core.result.Result forms.two_layer.Entry api.refusal.Refusal)
  := do
  let o ← core.slice.Slice.split_first b
  let r ← core.option.Option.ok_or o api.refusal.Refusal.Length
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let (first, map) := p
    let shard ← lift (first &&& 15#u8)
    let i ← header.Header.keys_a_shard c
    let full ← lift (UScalar.cast .Usize i)
    let i1 ← header.Header.impl.ln c
    let places ← 1#usize <<< i1
    let i2 ← header.Header.impl.n c
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← lift (core.convert.num.FromUsizeU8.from shard)
    let i5 ← i4 * full
    let i6 ← lift (core.num.Usize.saturating_sub i3 i5)
    let indices ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i6 full
    let i7 ← places / 64#usize
    let r1 ← bytes.bits map indices i7
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (bits, count) := val
      let v ← header.Header.impl.version c
      let i8 ← header.Version.spare v
      let i9 ← places - i8
      let r2 ← base.demand (count <= i9) api.refusal.Refusal.Bitmap
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i10 ← first >>> 4#i32
        let i11 ← core.convert.IntoFrom.into core.convert.FromUsizeU8 i10
        ok (core.result.Result.Ok { shard, pair_list := i11, bits, count })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          forms.two_layer.Entry (core.convert.FromSame api.refusal.Refusal)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        forms.two_layer.Entry (core.convert.FromSame api.refusal.Refusal)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      forms.two_layer.Entry (core.convert.FromSame api.refusal.Refusal)
      residual

/-- [aggregate_verify::forms::two_layer::read_entries]: loop body 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.two_layer.read_entries_loop.body
  (c : header.Header) (b : Slice Std.U8) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec forms.two_layer.Entry) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    forms.two_layer.Entry)) (core.result.Result (alloc.vec.Vec
    forms.two_layer.Entry) api.refusal.Refusal))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let i1 ← i * len
    let i2 ← i + 1#usize
    let i3 ← i2 * len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let r ← forms.two_layer.Entry.read c s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec forms.two_layer.Entry) (core.convert.FromSame
          api.refusal.Refusal) residual
      ok (done r1)

/-- [aggregate_verify::forms::two_layer::read_entries]: loop 0:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.two_layer.read_entries_loop
  (iter : core.ops.range.Range Std.Usize) (c : header.Header)
  (b : Slice Std.U8) (len : Std.Usize)
  (out : alloc.vec.Vec forms.two_layer.Entry) :
  Result (core.result.Result (alloc.vec.Vec forms.two_layer.Entry)
    api.refusal.Refusal)
  := do
  loop
    (fun (iter1, out1) => forms.two_layer.read_entries_loop.body c b len iter1
      out1)
    (iter, out)

/-- [aggregate_verify::forms::two_layer::read_entries]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.read_entries
  (c : header.Header) (b : Slice Std.U8) (count : Std.Usize) (len : Std.Usize)
  :
  Result (core.result.Result (alloc.vec.Vec forms.two_layer.Entry)
    api.refusal.Refusal)
  := do
  let out := alloc.vec.Vec.with_capacity forms.two_layer.Entry count
  forms.two_layer.read_entries_loop { start := 0#usize, «end» := count } c b
    len out

end aggregate_verify
