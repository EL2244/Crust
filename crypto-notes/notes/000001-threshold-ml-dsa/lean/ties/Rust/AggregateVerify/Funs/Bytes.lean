-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiRefusal
import Rust.AggregateVerify.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::bytes::acc_and_proof]:
    Source: 'aggregate/verify/src/bytes.rs' -/
def _root_.aggregate_verify.bytes.acc_and_proof
  (words : Slice Std.U8) (ed : Std.Usize) (nv : Std.Usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    Std.U64)) api.refusal.Refusal)
  := do
  let w ← base.whole_words words
  let i ← nv + 1#usize
  let na ← ed * i
  let i1 := alloc.vec.Vec.len w
  if i1 < na
  then
    ok (core.result.Result.Err (api.refusal.Refusal.Proof base.Error.Length))
  else
    let s := alloc.vec.Vec.deref w
    let (acc, proof) ← core.slice.Slice.split_at s na
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 acc
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 proof
    ok (core.result.Result.Ok (v, v1))

/-- [aggregate_verify::bytes::ones]: loop body 0:
    Source: 'aggregate/verify/src/bytes.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.bytes.ones_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (s : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Slice.index_usize words i
    let i2 ← core.num.U64.count_ones i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let s1 ← s + i3
    ok (cont (iter1, s1))

/-- [aggregate_verify::bytes::ones]: loop 0:
    Source: 'aggregate/verify/src/bytes.rs' -/
@[rust_loop]
def _root_.aggregate_verify.bytes.ones_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (s : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, s1) => bytes.ones_loop.body words iter1 s1)
    (iter, s)

/-- [aggregate_verify::bytes::ones]:
    Source: 'aggregate/verify/src/bytes.rs' -/
def _root_.aggregate_verify.bytes.ones (words : Slice Std.U64) : Result Std.Usize := do
  let i := Slice.len words
  bytes.ones_loop { start := 0#usize, «end» := i } words 0#usize

/-- [aggregate_verify::bytes::spread]: loop body 0:
    Source: 'aggregate/verify/src/bytes.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.bytes.spread_loop.body
  (bitmap : Slice Std.U8) (n : Std.Usize) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (core.result.Result (alloc.vec.Vec Std.U64) api.refusal.Refusal))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let x ← Slice.index_usize bitmap i
    let lo ← 8#usize * i
    let i1 ← lo + 8#usize
    let keep ←
      if i1 <= n
      then ok 255#u8
      else
        do
        let i2 ← lift (core.num.Usize.saturating_sub n lo)
        let i3 ← 1#u16 <<< i2
        let i4 ← lift (UScalar.cast .U8 i3)
        i4 - 1#u8
    let i2 ← lift (~~~ keep)
    let i3 ← lift (x &&& i2)
    if i3 != 0#u8
    then ok (done (core.result.Result.Err api.refusal.Refusal.Bitmap))
    else
      let i4 ← i / 8#usize
      if i4 < words
      then
        let i5 ← lift (core.convert.num.FromU64U8.from x)
        let i6 ← i % 8#usize
        let i7 ← 8#usize * i6
        let i8 ← i5 <<< i7
        let i9 ← i / 8#usize
        let (i10, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.U64) out i9
        let i11 ← lift (i10 ||| i8)
        let out1 := index_mut_back i11
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [aggregate_verify::bytes::spread]: loop 0:
    Source: 'aggregate/verify/src/bytes.rs' -/
@[rust_loop]
def _root_.aggregate_verify.bytes.spread_loop
  (iter : core.ops.range.Range Std.Usize) (bitmap : Slice Std.U8)
  (n : Std.Usize) (words : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) api.refusal.Refusal)
  := do
  loop
    (fun (iter1, out1) => bytes.spread_loop.body bitmap n words iter1 out1)
    (iter, out)

/-- [aggregate_verify::bytes::spread]:
    Source: 'aggregate/verify/src/bytes.rs' -/
def _root_.aggregate_verify.bytes.spread
  (bitmap : Slice Std.U8) (n : Std.Usize) (words : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) api.refusal.Refusal)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 words
  let i := Slice.len bitmap
  bytes.spread_loop { start := 0#usize, «end» := i } bitmap n words out

/-- [aggregate_verify::bytes::bits]:
    Source: 'aggregate/verify/src/bytes.rs' -/
def _root_.aggregate_verify.bytes.bits
  (bitmap : Slice Std.U8) (n : Std.Usize) (words : Std.Usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U64) × Std.Usize)
    api.refusal.Refusal)
  := do
  let r ← bytes.spread bitmap n words
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let s1 ← bytes.ones s
    if s1 = 0#usize
    then ok (core.result.Result.Err api.refusal.Refusal.Bitmap)
    else ok (core.result.Result.Ok (val, s1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U64) × Std.Usize) (core.convert.FromSame
      api.refusal.Refusal) residual

end aggregate_verify
