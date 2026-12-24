-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.ApiMessage
import Rust.AggregateVerify.Funs.Padding
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiMessage
import Rust.AggregateVerify.Types.MessageForms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::made::{impl core::ops::function::FnOnce<(core::num::error::TryFromIntError,), aggregate_verify::api::message::TooLong> for aggregate_verify::api::message::{aggregate_verify::api::message::Message}::made::{closure}}::call_once]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.made.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorTooLong.call_once
  (c : api.message.Message.made.closure)
  (tupled_args : core.num.error.TryFromIntError) :
  Result api.message.TooLong
  := do
  ok ()

/-- Trait implementation: [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::made::{impl core::ops::function::FnOnce<(core::num::error::TryFromIntError,), aggregate_verify::api::message::TooLong> for aggregate_verify::api::message::{aggregate_verify::api::message::Message}::made::{closure}}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.Message.made.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorTooLong
  : core.ops.function.FnOnce api.message.Message.made.closure
  core.num.error.TryFromIntError api.message.TooLong := {
  call_once :=
    api.message.Message.made.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorTooLong.call_once
}

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::made]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.made
  (form : Std.U8) (ctx : Slice Std.U8) (rest : Slice Std.U8) :
  Result (core.result.Result api.message.Message api.message.TooLong)
  := do
  let i := Slice.len ctx
  let r ← U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i
  let r1 ←
    core.result.Result.map_err
      api.message.Message.made.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorTooLong
      r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len rest
    if i1 > api.message.MAX_M_PRIME
    then ok (core.result.Result.Err ())
    else
      let i2 := Slice.len ctx
      let i3 ← 2#usize + i2
      let i4 := Slice.len rest
      let i5 ← i3 + i4
      if i5 > api.message.MAX_M_PRIME
      then ok (core.result.Result.Err ())
      else
        let i6 := Slice.len ctx
        let i7 ← 2#usize + i6
        let i8 := Slice.len rest
        let i9 ← i7 + i8
        let a := Array.repeat 27#usize 0#u64
        let a1 := Array.repeat 208#usize 0#u8
        let (s, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
            { «end» := 2#usize }
        let s1 ← lift (Array.to_slice (Array.make 2#usize [ form, val ]))
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let a2 := index_mut_back s2
        let i10 := Slice.len ctx
        let i11 ← 2#usize + i10
        let (s3, index_mut_back1) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a2
            { start := 2#usize, «end» := i11 }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 ctx
        let a3 := index_mut_back1 s4
        let i12 := Slice.len ctx
        let i13 ← 2#usize + i12
        let (s5, index_mut_back2) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a3
            { start := i13, «end» := i9 }
        let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 rest
        let a4 := index_mut_back2 s6
        let i14 ← core.num.Usize.div_ceil i9 8#usize
        let a5 ← api.message.read_words a a4 i14
        let a6 ← padding.pad a5 i9
        ok (core.result.Result.Ok { len := i9, words := a6, mprime := a4 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      api.message.Message (core.convert.FromSame api.message.TooLong) residual

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::new]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.new
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result api.message.Message api.message.TooLong)
  := do
  api.message.Message.made 0#u8 ctx msg

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::prehashed]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.prehashed
  (ctx : Slice Std.U8) (function : api.message.PreHash)
  (digest : Array Std.U8 64#usize) :
  Result (core.result.Result api.message.Message api.message.TooLong)
  := do
  let rest := Array.repeat 75#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) rest
      { «end» := 10#usize }
  let s1 ←
    lift (Array.to_slice
      (Array.make 10#usize [
        6#u8, 9#u8, 96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 2#u8
        ]))
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let (rest1, i) ←
    match function with
    | api.message.PreHash.Sha512 =>
      let rest2 := index_mut_back s2
      ok (rest2, 3#u8)
    | api.message.PreHash.Sha3_512 =>
      let rest2 := index_mut_back s2
      ok (rest2, 10#u8)
    | api.message.PreHash.Shake256 =>
      let rest2 := index_mut_back s2
      ok (rest2, 12#u8)
  let rest2 ← Array.update rest1 10#usize i
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) rest2
      { start := 11#usize }
  let s4 ← lift (Array.to_slice digest)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let rest3 := index_mut_back1 s5
  let s6 ← lift (Array.to_slice rest3)
  api.message.Message.made 1#u8 ctx s6

end aggregate_verify
