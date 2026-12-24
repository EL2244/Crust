-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::wire::{gyre_helped::wire::Reader<'a>}::end]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Reader.end
  (self : wire.Reader) : Result (core.result.Result Unit wire.Abort) := do
  let i := Slice.len self.bytes
  if self.at = i
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::wire::{gyre_helped::wire::Reader<'a>}::bytes]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Reader.impl.bytes
  (self : wire.Reader) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) wire.Abort) × wire.Reader)
  := do
  let i := Slice.len self.bytes
  let i1 ← i - self.at
  if n > i1
  then ok (core.result.Result.Err wire.Abort.Malformed, self)
  else
    let i2 ← self.at + n
    let out ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) self.bytes { start := self.at, «end» := i2 }
    let i3 ← self.at + n
    ok (core.result.Result.Ok out, { self with «at» := i3 })

/-- [gyre_helped::wire::{gyre_helped::wire::Reader<'a>}::number]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Reader.number
  (self : wire.Reader) (limit : Std.Usize) :
  Result ((core.result.Result Std.Usize wire.Abort) × wire.Reader)
  := do
  let i ← self.at + 4#usize
  let i1 := Slice.len self.bytes
  if i > i1
  then ok (core.result.Result.Err wire.Abort.Malformed, self)
  else
    let b := Array.repeat 4#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let i2 ← self.at + 4#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) self.bytes { start := self.at, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let i3 ← self.at + 4#usize
    let b1 := to_slice_mut_back s2
    let i4 ← lift (core.num.U32.from_le_bytes b1)
    let n ← lift (UScalar.cast .Usize i4)
    if n > limit
    then
      ok (core.result.Result.Err wire.Abort.Malformed,
        { self with «at» := i3 })
    else ok (core.result.Result.Ok n, { self with «at» := i3 })

/-- [gyre_helped::wire::unpack]: loop body 0:
    Source: 'gyre-helped/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.wire.unpack_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (acc : Std.U64) (bits : Std.I32)
  («at» : Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U64 × Std.I32 × Std.Usize × Bool) ((alloc.vec.Vec Std.U32) ×
    Std.U64 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, acc, ok1))
  | some _ =>
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< bits
    let acc1 ← lift (acc ||| i2)
    let i3 ← «at» + 1#usize
    let i4 ← Slice.index_usize b i3
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← bits + 8#i32
    let i7 ← i5 <<< i6
    let acc2 ← lift (acc1 ||| i7)
    let at1 ← «at» + 2#usize
    let bits1 ← bits + 16#i32
    let (acc3, bits2, at2) ←
      if bits1 < 23#i32
      then
        do
        let i8 ← Slice.index_usize b at1
        let i9 ← lift (UScalar.cast .U64 i8)
        let i10 ← i9 <<< bits1
        let acc4 ← lift (acc2 ||| i10)
        let at3 ← at1 + 1#usize
        let bits3 ← bits1 + 8#i32
        ok (acc4, bits3, at3)
      else ok (acc2, bits1, at1)
    let i8 ← lift (acc3 &&& 8388607#u64)
    let v ← lift (UScalar.cast .U32 i8)
    let acc4 ← acc3 >>> 23#i32
    let bits3 ← bits2 - 23#i32
    let ok2 ← if v >= mldsa.ring.Q
              then ok false
              else ok ok1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1, acc4, bits3, at2, ok2))

/-- [gyre_helped::wire::unpack]: loop 0:
    Source: 'gyre-helped/src/wire.rs' -/
@[rust_loop]
def _root_.gyre_helped.wire.unpack_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U32) (acc : Std.U64) (bits : Std.I32)
  («at» : Std.Usize) (ok1 : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Std.U64 × Bool)
  := do
  loop
    (fun (iter1, out1, acc1, bits1, at1, ok2) => wire.unpack_loop.body b iter1
      out1 acc1 bits1 at1 ok2)
    (iter, out, acc, bits, «at», ok1)

/-- [gyre_helped::wire::unpack]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.unpack
  (b : Slice Std.U8) (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) wire.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  let (out1, acc, ok1) ←
    wire.unpack_loop { start := 0#usize, «end» := n } b out 0#u64 0#i32 0#usize
      true
  if acc != 0#u64
  then ok (core.result.Result.Err wire.Abort.Malformed)
  else
    if ok1
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::wire::{gyre_helped::wire::Reader<'a>}::values]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Reader.values
  (self : wire.Reader) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U32) wire.Abort) ×
    wire.Reader)
  := do
  let (r, self1) ← wire.Reader.number self n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val != n
    then ok (core.result.Result.Err wire.Abort.Malformed, self1)
    else
      let i ← 23#usize * n
      let size ← core.num.Usize.div_ceil i 8#usize
      let (r1, self2) ← wire.Reader.impl.bytes self1 size
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ← wire.unpack val1 n
        ok (r2, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual
        ok (r2, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

/-- [gyre_helped::wire::{gyre_helped::wire::Reader<'a>}::new]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Reader.new (bytes : Slice Std.U8) : Result wire.Reader := do
  ok { bytes, «at» := 0#usize }

/-- [gyre_helped::wire::{gyre_helped::wire::Writer}::finish]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Writer.finish
  (self : wire.Writer) : Result (alloc.vec.Vec Std.U8) := do
  ok self.out

/-- [gyre_helped::wire::{gyre_helped::wire::Writer}::bytes]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Writer.bytes
  (self : wire.Writer) (b : Slice Std.U8) : Result wire.Writer := do
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.out b
  ok { out := v }

/-- [gyre_helped::wire::{gyre_helped::wire::Writer}::number]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Writer.number
  (self : wire.Writer) (n : Std.Usize) : Result wire.Writer := do
  let i ← lift (UScalar.cast .U32 n)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.out s
  ok { out := v }

/-- [gyre_helped::wire::{gyre_helped::wire::Writer}::new]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Writer.new : Result wire.Writer := do
  ok { out := (alloc.vec.Vec.new Std.U8) }

/-- [gyre_helped::wire::{gyre_helped::wire::Writer}::values]: loop body 1:
    Source: 'gyre-helped/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.wire.Writer.values_loop0_loop0.body
  (self : wire.Writer) (acc : Std.U64) (bits : Std.I32) :
  Result (ControlFlow (wire.Writer × Std.U64 × Std.I32) (wire.Writer × Std.U64
    × Std.I32))
  := do
  if bits >= 8#i32
  then
    let i ← lift (UScalar.cast .U8 acc)
    let v ← alloc.vec.Vec.push self.out i
    let acc1 ← acc >>> 8#i32
    let bits1 ← bits - 8#i32
    ok (cont ({ out := v }, acc1, bits1))
  else ok (done (self, acc, bits))

/-- [gyre_helped::wire::{gyre_helped::wire::Writer}::values]: loop 1:
    Source: 'gyre-helped/src/wire.rs' -/
@[rust_loop]
def _root_.gyre_helped.wire.Writer.values_loop0_loop0
  (self : wire.Writer) (acc : Std.U64) (bits : Std.I32) :
  Result (wire.Writer × Std.U64 × Std.I32)
  := do
  loop
    (fun (self1, acc1, bits1) => wire.Writer.values_loop0_loop0.body self1 acc1
      bits1)
    (self, acc, bits)

/-- [gyre_helped::wire::{gyre_helped::wire::Writer}::values]: loop body 0:
    Source: 'gyre-helped/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.wire.Writer.values_loop0.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : wire.Writer) (acc : Std.U64) (bits : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer × Std.U64
    × Std.I32) (wire.Writer × Std.U64 × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, acc, bits))
  | some i =>
    let i1 ← Slice.index_usize v i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< bits
    let acc1 ← lift (acc ||| i3)
    let bits1 ← bits + 23#i32
    let (self1, acc2, bits2) ← wire.Writer.values_loop0_loop0 self acc1 bits1
    ok (cont (iter1, self1, acc2, bits2))

/-- [gyre_helped::wire::{gyre_helped::wire::Writer}::values]: loop 0:
    Source: 'gyre-helped/src/wire.rs' -/
@[rust_loop]
def _root_.gyre_helped.wire.Writer.values_loop0
  (iter : core.ops.range.Range Std.Usize) (self : wire.Writer)
  (v : Slice Std.U32) (acc : Std.U64) (bits : Std.I32) :
  Result (wire.Writer × Std.U64 × Std.I32)
  := do
  loop
    (fun (iter1, self1, acc1, bits1) => wire.Writer.values_loop0.body v iter1
      self1 acc1 bits1)
    (iter, self, acc, bits)

/-- [gyre_helped::wire::{gyre_helped::wire::Writer}::values]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Writer.values
  (self : wire.Writer) (v : Slice Std.U32) : Result wire.Writer := do
  let i := Slice.len v
  let self1 ← wire.Writer.number self i
  let i1 := Slice.len v
  let (self2, acc, bits) ←
    wire.Writer.values_loop0 { start := 0#usize, «end» := i1 } self1 v 0#u64
      0#i32
  if bits > 0#i32
  then
    let i2 ← lift (UScalar.cast .U8 acc)
    let v1 ← alloc.vec.Vec.push self2.out i2
    ok { out := v1 }
  else ok self2

/-- [gyre_helped::wire::{gyre_helped::wire::Reader<'a>}::list]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Reader.list
  (self : wire.Reader) (limit : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U32) wire.Abort) ×
    wire.Reader)
  := do
  let (r, self1) ← wire.Reader.number self limit
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    wire.Reader.values { self with bytes := self1.bytes } val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

/-- [gyre_helped::wire::{gyre_helped::wire::Reader<'a>}::short]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Reader.short
  (self : wire.Reader) :
  Result ((core.result.Result (Array Std.U8 32#usize) wire.Abort) ×
    wire.Reader)
  := do
  let (r, self1) ← wire.Reader.impl.bytes self 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val
    let out1 := to_slice_mut_back s1
    ok (core.result.Result.Ok out1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 32#usize) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

/-- [gyre_helped::wire::{gyre_helped::wire::Reader<'a>}::digest]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.Reader.digest
  (self : wire.Reader) :
  Result ((core.result.Result (Array Std.U8 64#usize) wire.Abort) ×
    wire.Reader)
  := do
  let (r, self1) ← wire.Reader.impl.bytes self 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val
    let out1 := to_slice_mut_back s1
    ok (core.result.Result.Ok out1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

end gyre_helped
