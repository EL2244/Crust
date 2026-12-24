-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::pack::{ogive::pack::Reader}::skip]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.Reader.skip
  (self : pack.Reader) (b : Slice Std.U8) (n : Std.Usize) :
  Result ((core.result.Result Std.Usize Abort) × pack.Reader)
  := do
  let i := Slice.len b
  let i1 ← i - self.at
  if n > i1
  then ok (core.result.Result.Err self.refusal, self)
  else
    let i2 ← self.at + n
    let i3 ← i2 - n
    ok (core.result.Result.Ok i3, { self with «at» := i2 })

/-- [ogive::pack::{ogive::pack::Reader}::array]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.Reader.array
  (N : Std.Usize) (self : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result (Array Std.U8 N) Abort) × pack.Reader)
  := do
  let (r, self1) ← pack.Reader.skip self b N
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := Array.repeat N 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let i ← val + N
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := val, «end» := i }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := to_slice_mut_back s2
    ok (core.result.Result.Ok out1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 N) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [ogive::pack::{ogive::pack::Reader}::word]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.Reader.word
  (self : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result Std.U16 Abort) × pack.Reader)
  := do
  let (r, self1) ← pack.Reader.array 2#usize self b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.num.U16.from_le_bytes val)
    ok (core.result.Result.Ok i, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U16 (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [ogive::pack::{ogive::pack::Reader}::byte]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.Reader.byte
  (self : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result Std.U8 Abort) × pack.Reader)
  := do
  let (r, self1) ← pack.Reader.skip self b 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Slice.index_usize b val
    ok (core.result.Result.Ok i, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U8 (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [ogive::pack::bits_at]: loop body 0:
    Source: 'ogive/src/pack.rs' -/
@[rust_loop_body]
def _root_.ogive.pack.bits_at_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (width : Std.Usize) (done1 : Std.Usize)
  (x : Std.U64) :
  Result (ControlFlow (Std.Usize × Std.U64) Std.U64)
  := do
  if done1 < width
  then
    let i ← «at» + done1
    let used ← i % 8#usize
    let i1 ← width - done1
    let i2 ← 8#usize - used
    let step ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let i3 ← «at» + done1
    let i4 ← i3 / 8#usize
    let i5 ← Slice.index_usize b i4
    let i6 ← i5 >>> used
    let i7 ← lift (core.convert.num.FromU64U8.from i6)
    let i8 ← 1#u64 <<< step
    let i9 ← i8 - 1#u64
    let i10 ← lift (i7 &&& i9)
    let i11 ← i10 <<< done1
    let x1 ← lift (x ||| i11)
    let done2 ← done1 + step
    ok (cont (done2, x1))
  else ok (done x)

/-- [ogive::pack::bits_at]: loop 0:
    Source: 'ogive/src/pack.rs' -/
@[rust_loop]
def _root_.ogive.pack.bits_at_loop
  (b : Slice Std.U8) («at» : Std.Usize) (width : Std.Usize) (done1 : Std.Usize)
  (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (done2, x1) => pack.bits_at_loop.body b «at» width done2 x1)
    (done1, x)

/-- [ogive::pack::bits_at]:
    Source: 'ogive/src/pack.rs' -/
@[reducible]
def _root_.ogive.pack.bits_at
  (b : Slice Std.U8) («at» : Std.Usize) (width : Std.Usize) :
  Result Std.U64
  := do
  pack.bits_at_loop b «at» width 0#usize 0#u64

/-- [ogive::pack::holds_bits]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.holds_bits (b : Slice Std.U8) (count : Std.Usize) : Result Bool := do
  let i := Slice.len b
  let i1 ← core.num.Usize.div_ceil count 8#usize
  if i = i1
  then
    let i2 ← count % 8#usize
    if i2 = 0#usize
    then ok true
    else
      let i3 ← count / 8#usize
      let i4 ← Slice.index_usize b i3
      let i5 ← count % 8#usize
      let i6 ← i4 >>> i5
      ok (i6 = 0#u8)
  else ok false

/-- [ogive::pack::{ogive::pack::Bits}::put]: loop body 0:
    Source: 'ogive/src/pack.rs' -/
@[rust_loop_body]
def _root_.ogive.pack.Bits.put_loop.body
  (self : pack.Bits) (left : Std.Usize) (x : Std.U64) :
  Result (ControlFlow (pack.Bits × Std.Usize × Std.U64) pack.Bits)
  := do
  if left > 0#usize
  then
    let used ← self.at % 8#usize
    let i ← 8#usize - used
    let step ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize left i
    let i1 ← 1#u64 <<< step
    let i2 ← i1 - 1#u64
    let i3 ← lift (x &&& i2)
    let i4 ← lift (UScalar.cast .U8 i3)
    let i5 ← i4 <<< used
    let v := self.bytes
    let i6 ← self.at / 8#usize
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        i6
    let i8 ← lift (i7 ||| i5)
    let x1 ← x >>> step
    let i9 ← self.at + step
    let left1 ← left - step
    let v1 := index_mut_back i8
    ok (cont ({ bytes := v1, «at» := i9 }, left1, x1))
  else ok (done self)

/-- [ogive::pack::{ogive::pack::Bits}::put]: loop 0:
    Source: 'ogive/src/pack.rs' -/
@[rust_loop]
def _root_.ogive.pack.Bits.put_loop
  (self : pack.Bits) (left : Std.Usize) (x : Std.U64) : Result pack.Bits := do
  loop
    (fun (self1, left1, x1) => pack.Bits.put_loop.body self1 left1 x1)
    (self, left, x)

/-- [ogive::pack::{ogive::pack::Bits}::put]:
    Source: 'ogive/src/pack.rs' -/
@[reducible]
def _root_.ogive.pack.Bits.put
  (self : pack.Bits) (x : Std.U64) (width : Std.Usize) : Result pack.Bits := do
  pack.Bits.put_loop self width x

/-- [ogive::pack::{ogive::pack::Bits}::new]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.Bits.new (count : Std.Usize) : Result pack.Bits := do
  let i ← core.num.Usize.div_ceil count 8#usize
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let w ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  ok { bytes := w, «at» := 0#usize }

/-- [ogive::pack::{ogive::pack::Reader}::done]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.Reader.done
  (self : pack.Reader) (b : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len b
  if self.at = i
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err self.refusal)

/-- [ogive::pack::{ogive::pack::Reader}::new]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.Reader.new (refusal : Abort) : Result pack.Reader := do
  ok { «at» := 0#usize, refusal }

/-- [ogive::pack::{ogive::pack::Reader}::take]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.Reader.take
  (self : pack.Reader) (b : Slice Std.U8) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × pack.Reader)
  := do
  let (r, self1) ← pack.Reader.skip self b n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← val + n
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := val, «end» := i }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (core.result.Result.Ok v, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [ogive::pack::join]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.join
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b

/-- [ogive::pack::{ogive::pack::Reader}::rest]:
    Source: 'ogive/src/pack.rs' -/
def _root_.ogive.pack.Reader.rest
  (self : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × pack.Reader)
  := do
  let i := Slice.len b
  let i1 ← i - self.at
  pack.Reader.take self b i1

end ogive
