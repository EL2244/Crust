-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Field
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::wire::{pingo::wire::Reader<'a>}::take]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.Reader.take
  (self : wire.Reader) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) Abort) × wire.Reader)
  := do
  let i := Slice.len self.b
  let i1 ← i - self.at
  if i1 < n
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let i2 ← self.at + n
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) self.b { start := self.at, «end» := i2 }
    let i3 ← self.at + n
    ok (core.result.Result.Ok s, { self with «at» := i3 })

/-- [pingo::wire::{pingo::wire::Reader<'a>}::array]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.Reader.array
  (N : Std.Usize) (self : wire.Reader) :
  Result ((core.result.Result (Array Std.U8 N) Abort) × wire.Reader)
  := do
  let a := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let (r, self1) ← wire.Reader.take self N
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val
    let a1 := to_slice_mut_back s1
    ok (core.result.Result.Ok a1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 N) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [pingo::wire::{pingo::wire::Reader<'a>}::field]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.Reader.field
  (self : wire.Reader) :
  Result ((core.result.Result field.Fe Abort) × wire.Reader)
  := do
  let (r, self1) ← wire.Reader.array 32#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← field.Fe.decode val
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed, self1)
    | some x => ok (core.result.Result.Ok x, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        field.Fe (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [pingo::wire::unpack]: loop body 1:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.unpack_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.U32) (acc : Std.U64) (n : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.U32 × Std.Usize) (Std.U64 × Std.U32 ×
    Std.Usize))
  := do
  if n < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< n
    let acc1 ← lift (acc ||| i2)
    let at1 ← «at» + 1#usize
    let n1 ← n + 8#u32
    ok (cont (acc1, n1, at1))
  else ok (done (acc, n, «at»))

/-- [pingo::wire::unpack]: loop 1:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.unpack_loop0_loop0
  (b : Slice Std.U8) (bits : Std.U32) (acc : Std.U64) (n : Std.U32)
  («at» : Std.Usize) :
  Result (Std.U64 × Std.U32 × Std.Usize)
  := do
  loop
    (fun (acc1, n1, at1) => wire.unpack_loop0_loop0.body b bits acc1 n1 at1)
    (acc, n, «at»)

/-- [pingo::wire::unpack]: loop body 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.unpack_loop0.body
  (b : Slice Std.U8) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (acc : Std.U64) (n : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U64 × Std.U32 × Std.Usize) ((alloc.vec.Vec Std.U32) ×
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, acc))
  | some _ =>
    let (acc1, n1, at1) ← wire.unpack_loop0_loop0 b bits acc n «at»
    let i ← 1#u64 <<< bits
    let i1 ← i - 1#u64
    let i2 ← lift (acc1 &&& i1)
    let i3 ← lift (UScalar.cast .U32 i2)
    let out1 ← alloc.vec.Vec.push out i3
    let acc2 ← acc1 >>> bits
    let n2 ← n1 - bits
    ok (cont (iter1, out1, acc2, n2, at1))

/-- [pingo::wire::unpack]: loop 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.unpack_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (bits : Std.U32)
  (out : alloc.vec.Vec Std.U32) (acc : Std.U64) (n : Std.U32)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Std.U64)
  := do
  loop
    (fun (iter1, out1, acc1, n1, at1) => wire.unpack_loop0.body b bits iter1
      out1 acc1 n1 at1)
    (iter, out, acc, n, «at»)

/-- [pingo::wire::unpack]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.unpack
  (b : Slice Std.U8) (bits : Std.U32) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let i := Slice.len b
  let i1 ← lift (UScalar.cast .Usize bits)
  let i2 ← count * i1
  let i3 ← core.num.Usize.div_ceil i2 8#usize
  if i != i3
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let out := alloc.vec.Vec.with_capacity Std.U32 count
    let (out1, acc) ←
      wire.unpack_loop0 { start := 0#usize, «end» := count } b bits out 0#u64
        0#u32 0#usize
    if acc = 0#u64
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [pingo::wire::{pingo::wire::Reader<'a>}::done]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.Reader.done
  (self : wire.Reader) : Result (core.result.Result Unit Abort) := do
  let i := Slice.len self.b
  if self.at = i
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Malformed)

/-- [pingo::wire::{pingo::wire::Reader<'a>}::new]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.Reader.new (b : Slice Std.U8) : Result wire.Reader := do
  ok { b, «at» := 0#usize }

/-- [pingo::wire::masked_len]: loop body 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.masked_len_loop.body
  (sizes : Slice Std.U8) (extra : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let i1 ← Slice.index_usize sizes i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← i2 + extra
    let i4 ← lift (UScalar.cast .Usize i3)
    let bits1 ← bits + i4
    ok (cont (iter1, bits1))

/-- [pingo::wire::masked_len]: loop 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.masked_len_loop
  (iter : core.ops.range.Range Std.Usize) (sizes : Slice Std.U8)
  (extra : Std.U32) (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => wire.masked_len_loop.body sizes extra iter1 bits1)
    (iter, bits)

/-- [pingo::wire::masked_len]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.masked_len
  (sizes : Slice Std.U8) (extra : Std.U32) : Result Std.Usize := do
  let i := Slice.len sizes
  let bits ←
    wire.masked_len_loop { start := 0#usize, «end» := i } sizes extra 0#usize
  core.num.Usize.div_ceil bits 8#usize

/-- [pingo::wire::unpack_masked]: loop body 1:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.unpack_masked_loop0_loop0.body
  (bytes : Slice Std.U8) (b : Std.U32) (acc : Std.U128) (n : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.U32 × Std.Usize) (Std.U128 × Std.U32 ×
    Std.Usize))
  := do
  if n < b
  then
    let i ← Slice.index_usize bytes «at»
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← i1 <<< n
    let acc1 ← lift (acc ||| i2)
    let at1 ← «at» + 1#usize
    let n1 ← n + 8#u32
    ok (cont (acc1, n1, at1))
  else ok (done (acc, n, «at»))

/-- [pingo::wire::unpack_masked]: loop 1:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.unpack_masked_loop0_loop0
  (bytes : Slice Std.U8) (acc : Std.U128) (n : Std.U32) («at» : Std.Usize)
  (b : Std.U32) :
  Result (Std.U128 × Std.U32 × Std.Usize)
  := do
  loop
    (fun (acc1, n1, at1) => wire.unpack_masked_loop0_loop0.body bytes b acc1 n1
      at1)
    (acc, n, «at»)

/-- [pingo::wire::unpack_masked]: loop body 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.unpack_masked_loop0.body
  (bytes : Slice Std.U8) (sizes : Slice Std.U8) (extra : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128)
  (acc : Std.U128) (n : Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × Std.U128 × Std.U32 × Std.Usize) ((alloc.vec.Vec Std.I128) ×
    Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, acc))
  | some i =>
    let i1 ← Slice.index_usize sizes i
    let i2 ← lift (UScalar.cast .U32 i1)
    let b ← i2 + extra
    let (acc1, n1, at1) ← wire.unpack_masked_loop0_loop0 bytes acc n «at» b
    let i3 ← 1#u128 <<< b
    let i4 ← i3 - 1#u128
    let i5 ← lift (acc1 &&& i4)
    let i6 ← lift (UScalar.hcast .I128 i5)
    let i7 ← b - 1#u32
    let i8 ← 1#i128 <<< i7
    let i9 ← i6 - i8
    let out1 ← alloc.vec.Vec.push out i9
    let acc2 ← acc1 >>> b
    let n2 ← n1 - b
    ok (cont (iter1, out1, acc2, n2, at1))

/-- [pingo::wire::unpack_masked]: loop 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.unpack_masked_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (sizes : Slice Std.U8) (extra : Std.U32) (out : alloc.vec.Vec Std.I128)
  (acc : Std.U128) (n : Std.U32) («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.I128) × Std.U128)
  := do
  loop
    (fun (iter1, out1, acc1, n1, at1) => wire.unpack_masked_loop0.body bytes
      sizes extra iter1 out1 acc1 n1 at1)
    (iter, out, acc, n, «at»)

/-- [pingo::wire::unpack_masked]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.unpack_masked
  (bytes : Slice Std.U8) (sizes : Slice Std.U8) (extra : Std.U32) :
  Result (core.result.Result (alloc.vec.Vec Std.I128) Abort)
  := do
  let i := Slice.len bytes
  let i1 ← wire.masked_len sizes extra
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len sizes
    let out := alloc.vec.Vec.with_capacity Std.I128 i2
    let i3 := Slice.len sizes
    let (out1, acc) ←
      wire.unpack_masked_loop0 { start := 0#usize, «end» := i3 } bytes sizes
        extra out 0#u128 0#u32 0#usize
    if acc != 0#u128
    then
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          I128.Insts.ZeroizeDefaultIsZeroes) out1
      ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Ok out1)

/-- [pingo::wire::{pingo::wire::Reader<'a>}::number]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.Reader.number
  (self : wire.Reader) :
  Result ((core.result.Result Std.Usize Abort) × wire.Reader)
  := do
  let (r, self1) ← wire.Reader.array 2#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.num.U16.from_le_bytes val)
    let i1 ← lift (UScalar.cast .Usize i)
    ok (core.result.Result.Ok i1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [pingo::wire::pack_masked]: loop body 1:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.pack_masked_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (acc : Std.U128) (n : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
    ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32))
  := do
  if n >= 8#u32
  then
    let i ← lift (UScalar.cast .U8 acc)
    let out1 ← alloc.vec.Vec.push out i
    let acc1 ← acc >>> 8#i32
    let n1 ← n - 8#u32
    ok (cont (out1, acc1, n1))
  else ok (done (out, acc, n))

/-- [pingo::wire::pack_masked]: loop 1:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.pack_masked_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (acc : Std.U128) (n : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
  := do
  loop
    (fun (out1, acc1, n1) => wire.pack_masked_loop0_loop0.body out1 acc1 n1)
    (out, acc, n)

/-- [pingo::wire::pack_masked]: loop body 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.pack_masked_loop0.body
  (v : Slice Std.I128) (sizes : Slice Std.U8) (extra : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (acc : Std.U128) (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U128 × Std.U32) ((alloc.vec.Vec Std.U8) × Std.U128 ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, acc, n))
  | some i =>
    let i1 ← Slice.index_usize sizes i
    let i2 ← lift (UScalar.cast .U32 i1)
    let b ← i2 + extra
    let i3 ← Slice.index_usize v i
    let i4 ← b - 1#u32
    let i5 ← 1#i128 <<< i4
    let i6 ← lift (core.num.I128.wrapping_add i3 i5)
    let i7 ← lift (IScalar.hcast .U128 i6)
    let i8 ← i7 <<< n
    let acc1 ← lift (acc ||| i8)
    let n1 ← n + b
    let (out1, acc2, n2) ← wire.pack_masked_loop0_loop0 out acc1 n1
    ok (cont (iter1, out1, acc2, n2))

/-- [pingo::wire::pack_masked]: loop 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.pack_masked_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.I128)
  (sizes : Slice Std.U8) (extra : Std.U32) (out : alloc.vec.Vec Std.U8)
  (acc : Std.U128) (n : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
  := do
  loop
    (fun (iter1, out1, acc1, n1) => wire.pack_masked_loop0.body v sizes extra
      iter1 out1 acc1 n1)
    (iter, out, acc, n)

/-- [pingo::wire::pack_masked]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.pack_masked
  (v : Slice Std.I128) (sizes : Slice Std.U8) (extra : Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len sizes
  let (out1, acc, n) ←
    wire.pack_masked_loop0 { start := 0#usize, «end» := i } v sizes extra out
      0#u128 0#u32
  if n > 0#u32
  then let i1 ← lift (UScalar.cast .U8 acc)
       alloc.vec.Vec.push out1 i1
  else ok out1

/-- [pingo::wire::masked_fit]: loop body 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.masked_fit_loop.body
  (v : Slice Std.I128) (sizes : Slice Std.U8) (extra : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (outside : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some i =>
    let i1 ← Slice.index_usize sizes i
    let i2 ← lift (UScalar.cast .U32 i1)
    let b ← i2 + extra
    let i3 ← Slice.index_usize v i
    let i4 ← b - 1#u32
    let i5 ← 1#i128 <<< i4
    let i6 ← lift (core.num.I128.wrapping_add i3 i5)
    let i7 ← lift (IScalar.hcast .U128 i6)
    let i8 ← i7 >>> b
    let outside1 ← lift (outside ||| i8)
    ok (cont (iter1, outside1))

/-- [pingo::wire::masked_fit]: loop 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.masked_fit_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.I128)
  (sizes : Slice Std.U8) (extra : Std.U32) (outside : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, outside1) => wire.masked_fit_loop.body v sizes extra iter1
      outside1)
    (iter, outside)

/-- [pingo::wire::masked_fit]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.masked_fit
  (v : Slice Std.I128) (sizes : Slice Std.U8) (extra : Std.U32) :
  Result Bool
  := do
  let i := Slice.len sizes
  let outside ←
    wire.masked_fit_loop { start := 0#usize, «end» := i } v sizes extra 0#u128
  ok (outside = 0#u128)

/-- [pingo::wire::{pingo::wire::Reader<'a>}::score]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.Reader.score
  (self : wire.Reader) :
  Result ((core.result.Result Std.U16 Abort) × wire.Reader)
  := do
  let (r, self1) ← wire.Reader.number self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← val >>> params.SCORE_BITS
    if i = 0#usize
    then
      let i1 ← lift (UScalar.cast .U16 val)
      ok (core.result.Result.Ok i1, self1)
    else ok (core.result.Result.Err Abort.Malformed, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U16 (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [pingo::wire::pack]: loop body 1:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.pack_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (acc : Std.U64) (n : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
    ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32))
  := do
  if n >= 8#u32
  then
    let i ← lift (UScalar.cast .U8 acc)
    let out1 ← alloc.vec.Vec.push out i
    let acc1 ← acc >>> 8#i32
    let n1 ← n - 8#u32
    ok (cont (out1, acc1, n1))
  else ok (done (out, acc, n))

/-- [pingo::wire::pack]: loop 1:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.pack_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (acc : Std.U64) (n : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
  := do
  loop
    (fun (out1, acc1, n1) => wire.pack_loop0_loop0.body out1 acc1 n1)
    (out, acc, n)

/-- [pingo::wire::pack]: loop body 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop_body]
def _root_.pingo.wire.pack_loop0.body
  (values : Slice Std.U32) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (acc : Std.U64) (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.U32) ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, acc, n))
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< n
    let acc1 ← lift (acc ||| i3)
    let n1 ← n + bits
    let (out1, acc2, n2) ← wire.pack_loop0_loop0 out acc1 n1
    ok (cont (iter1, out1, acc2, n2))

/-- [pingo::wire::pack]: loop 0:
    Source: 'glaze/shared/src/wire.rs' -/
@[rust_loop]
def _root_.pingo.wire.pack_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (bits : Std.U32) (out : alloc.vec.Vec Std.U8) (acc : Std.U64) (n : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
  := do
  loop
    (fun (iter1, out1, acc1, n1) => wire.pack_loop0.body values bits iter1 out1
      acc1 n1)
    (iter, out, acc, n)

/-- [pingo::wire::pack]:
    Source: 'glaze/shared/src/wire.rs' -/
def _root_.pingo.wire.pack
  (values : Slice Std.U32) (bits : Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let (out1, acc, n) ←
    wire.pack_loop0 { start := 0#usize, «end» := i } values bits out 0#u64
      0#u32
  if n > 0#u32
  then let i1 ← lift (UScalar.cast .U8 acc)
       alloc.vec.Vec.push out1 i1
  else ok out1

end pingo
