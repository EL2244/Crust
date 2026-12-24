-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Keccak
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.InnerHash
import Rust.AggregateVerify.Types.Keccak
import Rust.AggregateVerify.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::inner_hash::ZERO_LANE]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.inner_hash.ZERO_LANE : Std.Usize := 16#usize

/-- [aggregate_verify::inner_hash::MSG]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.inner_hash.MSG : Std.Usize := 16#usize

/-- [aggregate_verify::inner_hash::call_input]: loop body 0:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.inner_hash.call_input_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l => let a ← Array.update s l 0#u64
              ok (cont (iter1, a))

/-- [aggregate_verify::inner_hash::call_input]: loop 0:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[rust_loop]
def _root_.aggregate_verify.inner_hash.call_input_loop
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, s1) => inner_hash.call_input_loop.body iter1 s1)
    (iter, s)

/-- [aggregate_verify::inner_hash::call_input]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.call_input
  (y : Array Std.U64 25#usize) (msg : Slice Std.U64) :
  Result (Array Std.U64 25#usize)
  := do
  let i := Slice.len msg
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) y { «end» := i }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s msg
  let i1 := Slice.len msg
  let y1 := index_mut_back s1
  let s2 ←
    inner_hash.call_input_loop { start := i1, «end» := inner_hash.MSG } y1
  Array.update s2 inner_hash.ZERO_LANE 0#u64

/-- [aggregate_verify::inner_hash::call]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.call
  (y : Array Std.U64 25#usize) (msg : Slice Std.U64) :
  Result (Array Std.U64 25#usize)
  := do
  let s ← inner_hash.call_input y msg
  shake.keccak12 s

/-- [aggregate_verify::inner_hash::{aggregate_verify::inner_hash::Hasher<D>}::finish]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.Hasher.finish
  {D : Std.Usize} (self : inner_hash.Hasher D) :
  Result (core.result.Result (shake.Digest D) base.Error)
  := do
  if self.left != 0#usize
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    let s ←
      if self.len = 0#usize
      then
        do
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) self.blk
            { «end» := self.n }
        inner_hash.call self.s s1
      else
        if self.n > 0#usize
        then
          do
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) 
              self.blk { «end» := self.n }
          inner_hash.call self.s s1
        else ok self.s
    let i ← shake.hw D
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) s
        { «end» := i }
    let d ← shake.Digest.new D s1
    ok (core.result.Result.Ok d)

/-- [aggregate_verify::inner_hash::{aggregate_verify::inner_hash::Hasher<D>}::feed]: loop body 0:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.inner_hash.Hasher.feed_loop.body
  (iter : core.slice.iter.Iter Std.U64) (a : Array Std.U64 25#usize)
  (a1 : Array Std.U64 16#usize) (i : Std.Usize) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (Array Std.U64
    25#usize) × (Array Std.U64 16#usize) × Std.Usize) ((Array Std.U64 25#usize)
    × (Array Std.U64 16#usize) × Std.Usize))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done (a, a1, i))
  | some w =>
    let (_, index_mut_back) ← Array.index_mut_usize a1 i
    let i1 ← i + 1#usize
    if i1 = inner_hash.MSG
    then
      let a2 := index_mut_back w
      let s ← lift (Array.to_slice a2)
      let a3 ← inner_hash.call a s
      ok (cont (iter1, a3, a2, 0#usize))
    else let a2 := index_mut_back w
         ok (cont (iter1, a, a2, i1))

/-- [aggregate_verify::inner_hash::{aggregate_verify::inner_hash::Hasher<D>}::feed]: loop 0:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[rust_loop]
def _root_.aggregate_verify.inner_hash.Hasher.feed_loop
  (iter : core.slice.iter.Iter Std.U64) (a : Array Std.U64 25#usize)
  (a1 : Array Std.U64 16#usize) (i : Std.Usize) :
  Result ((Array Std.U64 25#usize) × (Array Std.U64 16#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, a2, a3, i1) => inner_hash.Hasher.feed_loop.body iter1 a2 a3
      i1)
    (iter, a, a1, i)

/-- [aggregate_verify::inner_hash::{aggregate_verify::inner_hash::Hasher<D>}::feed]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.Hasher.feed
  {D : Std.Usize} (self : inner_hash.Hasher D) (m : Slice Std.U64) :
  Result ((core.result.Result Unit base.Error) × (inner_hash.Hasher D))
  := do
  let i := Slice.len m
  if i > self.left
  then ok (core.result.Result.Err base.Error.Encoding, self)
  else
    let i1 := Slice.len m
    let i2 ← self.left - i1
    let iter ←
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter m
    let (a, a1, i3) ← inner_hash.Hasher.feed_loop iter self.s self.blk self.n
    ok (core.result.Result.Ok (),
      { self with s := a, blk := a1, n := i3, left := i2 })

/-- [aggregate_verify::inner_hash::LEN_BOUND]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.inner_hash.LEN_BOUND : Result Std.Usize := 1#usize <<< 24#i32

/-- [aggregate_verify::inner_hash::DOM_BOUND]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.inner_hash.DOM_BOUND : Result Std.U64 := 1#u64 <<< 24#i32

/-- [aggregate_verify::inner_hash::TAG_BOUND]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.inner_hash.TAG_BOUND : Result Std.U64 := 1#u64 <<< 16#i32

/-- [aggregate_verify::inner_hash::iv_word]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.iv_word
  (tag : Std.U64) (dom : Std.U64) (len : Std.Usize) :
  Result (core.result.Result Std.U64 base.Error)
  := do
  let i ← inner_hash.TAG_BOUND
  if tag >= i
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    let i1 ← inner_hash.DOM_BOUND
    if dom >= i1
    then ok (core.result.Result.Err base.Error.Encoding)
    else
      let i2 ← inner_hash.LEN_BOUND
      if len >= i2
      then ok (core.result.Result.Err base.Error.Encoding)
      else
        let i3 ← dom <<< 16#i32
        let i4 ← tag + i3
        let i5 ← lift (UScalar.cast .U64 len)
        let i6 ← i5 <<< 40#i32
        let i7 ← i4 + i6
        ok (core.result.Result.Ok i7)

/-- [aggregate_verify::inner_hash::TRANSCRIPT]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.inner_hash.TRANSCRIPT : Std.U64 := 44#u64

/-- [aggregate_verify::inner_hash::IV_LANE]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.inner_hash.IV_LANE : Std.Usize := 23#usize

/-- [aggregate_verify::inner_hash::iv]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.iv
  (tag : Std.U64) (dom : Std.U64) (len : Std.Usize) :
  Result (core.result.Result (Array Std.U64 25#usize) base.Error)
  := do
  if dom = 0#u64
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    if dom = inner_hash.TRANSCRIPT
    then ok (core.result.Result.Err base.Error.Encoding)
    else
      let s := Array.repeat 25#usize 0#u64
      let r ← inner_hash.iv_word tag dom len
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ← Array.update s inner_hash.IV_LANE val
        ok (core.result.Result.Ok s1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array Std.U64 25#usize) (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::inner_hash::{aggregate_verify::inner_hash::Hasher<D>}::new]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.Hasher.new
  (D : Std.Usize) (len : Std.Usize) (dom : Std.U64) (tag : Std.U64) :
  Result (core.result.Result (inner_hash.Hasher D) base.Error)
  := do
  let r ← inner_hash.iv tag dom len
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 16#usize 0#u64
    ok (core.result.Result.Ok
      { s := val, blk := a, n := 0#usize, left := len, len })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (inner_hash.Hasher D) (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::inner_hash::hash_words]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.hash_words
  (D : Std.Usize) (m : Slice Std.U64) (dom : Std.U64) (tag : Std.U64) :
  Result (core.result.Result (shake.Digest D) base.Error)
  := do
  let i := Slice.len m
  let r ← inner_hash.Hasher.new D i dom tag
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, val1) ← inner_hash.Hasher.feed val m
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      inner_hash.Hasher.finish val1
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (shake.Digest D) (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (shake.Digest D) (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::inner_hash::hash]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.hash
  (D : Std.Usize) (m : Slice Std.U64) (dom : Std.U64) (tag : Std.U64) :
  Result (core.result.Result (shake.Digest D) base.Error)
  := do
  inner_hash.hash_words D m dom tag

/-- [aggregate_verify::inner_hash::MODE_LANE]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.inner_hash.MODE_LANE : Std.Usize := 24#usize

/-- [aggregate_verify::inner_hash::iv_salted]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.iv_salted
  (tag : Std.U64) (dom : Std.U64) (len : Std.Usize)
  (salt : Array Std.U64 7#usize) :
  Result (core.result.Result (Array Std.U64 25#usize) base.Error)
  := do
  let r ← inner_hash.iv tag dom len
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← inner_hash.IV_LANE - 6#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) val
        { start := i, «end» := inner_hash.IV_LANE }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) salt
        { «end» := 6#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let i1 ← Array.index_usize salt 6#usize
    let val1 := index_mut_back s2
    let val2 ← Array.update val1 inner_hash.MODE_LANE i1
    ok (core.result.Result.Ok val2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.U64 25#usize) (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::inner_hash::mask]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.mask (bits : Std.U32) : Result Std.U64 := do
  if bits >= 64#u32
  then ok core.num.U64.MAX
  else let i ← 1#u64 <<< bits
       i - 1#u64

/-- [aggregate_verify::inner_hash::EIGHTHS]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.inner_hash.EIGHTHS : Array Std.U64 8#usize :=
  Array.make 8#usize [
    256#u64, 234#u64, 215#u64, 197#u64, 181#u64, 165#u64, 152#u64, 139#u64
    ]

/-- [aggregate_verify::inner_hash::passes]:
    Source: 'aggregate/verify/src/inner_hash.rs' -/
def _root_.aggregate_verify.inner_hash.passes (w : Std.U64) (grind : Std.U32) : Result Bool := do
  let g ← lift (grind &&& 63#u32)
  let i ← grind >>> 6#i32
  let e ← lift (UScalar.cast .Usize i)
  let i1 ← inner_hash.mask g
  let i2 ← lift (w &&& i1)
  if i2 = 0#u64
  then
    if e = 0#usize
    then ok true
    else
      if e < 8#usize
      then
        let i3 ← w >>> g
        let i4 ← lift (i3 &&& 255#u64)
        let i5 ← Array.index_usize inner_hash.EIGHTHS e
        ok (i4 < i5)
      else ok false
  else ok false

/-- [aggregate_verify::inner_hash::OUTER_TAG]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.inner_hash.OUTER_TAG : Result Std.U64 := do
  let i ← inner_hash.TAG_BOUND
  i - 1#u64

end aggregate_verify
