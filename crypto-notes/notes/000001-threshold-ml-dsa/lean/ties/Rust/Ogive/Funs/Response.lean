-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Halves
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::response::packed]: loop body 0:
    Source: 'ogive/src/response.rs' -/
@[rust_loop_body]
def _root_.ogive.response.packed_loop.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (bits : pack.Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Bits) pack.Bits)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some p =>
    let i ← Slice.index_usize v p
    let i1 ← lift (core.convert.num.FromU64U32.from i)
    let bits1 ← pack.Bits.put bits i1 20#usize
    ok (cont (iter1, bits1))

/-- [ogive::response::packed]: loop 0:
    Source: 'ogive/src/response.rs' -/
@[rust_loop]
def _root_.ogive.response.packed_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (bits : pack.Bits) :
  Result pack.Bits
  := do
  loop
    (fun (iter1, bits1) => response.packed_loop.body v iter1 bits1)
    (iter, bits)

/-- [ogive::response::packed]:
    Source: 'ogive/src/response.rs' -/
def _root_.ogive.response.packed
  (v : Slice Std.U32) : Result (wipe.Wiped (alloc.vec.Vec Std.U8)) := do
  let i ← params.HALF_Z
  let i1 ← 20#usize * i
  let bits ← pack.Bits.new i1
  let i2 ← params.HALF_Z
  let bits1 ← response.packed_loop { start := 0#usize, «end» := i2 } v bits
  ok bits1.bytes

/-- [ogive::response::reduce]:
    Source: 'ogive/src/response.rs' -/
def _root_.ogive.response.reduce (x : Std.U64) : Result Std.U32 := do
  let i ← x >>> 20#i32
  let i1 ← lift (core.num.U64.wrapping_mul i 3#u64)
  let i2 ← lift (x &&& 1048575#u64)
  let x1 ← lift (core.num.U64.wrapping_add i1 i2)
  let i3 ← x1 >>> 20#i32
  let i4 ← lift (core.num.U64.wrapping_mul i3 3#u64)
  let i5 ← lift (x1 &&& 1048575#u64)
  let i6 ← lift (core.num.U64.wrapping_add i4 i5)
  let x2 ← lift (UScalar.cast .U32 i6)
  halves.add x2 0#u32 params.P

/-- [ogive::response::residue]:
    Source: 'ogive/src/response.rs' -/
def _root_.ogive.response.residue (x : Std.I64) : Result Std.U32 := do
  let i ← I64.Insts.CoreConvertFromU32.from params.P
  let i1 ← i <<< 20#i32
  let i2 ← lift (core.num.I64.wrapping_add x i1)
  let i3 ← lift (IScalar.hcast .U64 i2)
  response.reduce i3

/-- [ogive::response::respond]: loop body 0:
    Source: 'ogive/src/response.rs' -/
@[rust_loop_body]
def _root_.ogive.response.respond_loop.body
  (y : rime.parts.Vector) (w : rime.parts.Vector) (weight : Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (z : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U32))) (wipe.Wiped (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some p =>
    let s ← rime.parts.Vector.one w
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize s i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (core.convert.num.FromI64I32.from i2)
    let shift ← lift (core.num.I64.wrapping_mul i3 weight)
    let s1 ← rime.parts.Vector.one y
    let i4 ← p / 256#usize
    let i5 ← p % 256#usize
    let a1 ← Slice.index_usize s1 i4
    let i6 ← Array.index_usize a1 i5
    let i7 ← lift (core.convert.num.FromI64I32.from i6)
    let i8 ← lift (core.num.I64.wrapping_add shift i7)
    let i9 ← response.residue i8
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) z
        p
    let v := index_mut_back i9
    ok (cont (iter1, v))

/-- [ogive::response::respond]: loop 0:
    Source: 'ogive/src/response.rs' -/
@[rust_loop]
def _root_.ogive.response.respond_loop
  (iter : core.ops.range.Range Std.Usize) (y : rime.parts.Vector)
  (w : rime.parts.Vector) (weight : Std.I64)
  (z : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, z1) => response.respond_loop.body y w weight iter1 z1)
    (iter, z)

/-- [ogive::response::respond]:
    Source: 'ogive/src/response.rs' -/
def _root_.ogive.response.respond
  (y : rime.parts.Vector) (w : rime.parts.Vector) (weight : Std.I64) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U32))
  := do
  let i ← params.HALF_Z
  let i1 ← 2#usize * i
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let z ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 ← params.HALF_Z
  let i3 ← 2#usize * i2
  response.respond_loop { start := 0#usize, «end» := i3 } y w weight z

/-- [ogive::response::THIRD]
    Source: 'ogive/src/response.rs' -/
@[global_simps, irreducible] def _root_.ogive.response.THIRD : Std.I64 := 699049#i64

/-- [ogive::response::mask]: loop body 0:
    Source: 'ogive/src/response.rs' -/
@[rust_loop_body]
def _root_.ogive.response.mask_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (b : wipe.Wiped (alloc.vec.Vec Std.U8))
  (out : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec Std.U32))) (wipe.Wiped
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let s := alloc.vec.Vec.deref b
    let i ← 80#usize * p
    let i1 ← i + 40#usize
    let i2 ← pack.bits_at s i1 40#usize
    let high ← lift (core.num.U64.wrapping_mul i2 9#u64)
    let s1 := alloc.vec.Vec.deref b
    let i3 ← 80#usize * p
    let i4 ← pack.bits_at s1 i3 40#usize
    let i5 ← lift (core.num.U64.wrapping_add i4 high)
    let i6 ← response.reduce i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out p
    let v := index_mut_back i6
    ok (cont (iter1, b, v))

/-- [ogive::response::mask]: loop 0:
    Source: 'ogive/src/response.rs' -/
@[rust_loop]
def _root_.ogive.response.mask_loop
  (iter : core.ops.range.Range Std.Usize)
  (b : wipe.Wiped (alloc.vec.Vec Std.U8))
  (out : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, b1, out1) => response.mask_loop.body iter1 b1 out1)
    (iter, b, out)

/-- [ogive::response::mask]:
    Source: 'ogive/src/response.rs' -/
def _root_.ogive.response.mask
  (x : frame.Framed) : Result (wipe.Wiped (alloc.vec.Vec Std.U32)) := do
  let i ← params.HALF_Z
  let i1 ← 10#usize * i
  let b ← frame.Framed.stream x i1
  let i2 ← params.HALF_Z
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 ← params.HALF_Z
  response.mask_loop { start := 0#usize, «end» := i3 } b out

/-- [ogive::response::unpacked]: loop body 0:
    Source: 'ogive/src/response.rs' -/
@[rust_loop_body]
def _root_.ogive.response.unpacked_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some p =>
    let i ← 20#usize * p
    let i1 ← pack.bits_at b i 20#usize
    let i2 ← lift (UScalar.cast .U32 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out1
        p
    ok (cont (iter1, out1, fine && (i3 < params.P)))

/-- [ogive::response::unpacked]: loop 0:
    Source: 'ogive/src/response.rs' -/
@[rust_loop]
def _root_.ogive.response.unpacked_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U32) (fine : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => response.unpacked_loop.body b iter1 out1
      fine1)
    (iter, out, fine)

/-- [ogive::response::unpacked]:
    Source: 'ogive/src/response.rs' -/
def _root_.ogive.response.unpacked
  (b : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U32)) := do
  let i ← params.HALF_Z
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← params.HALF_Z
  let (out1, fine) ←
    response.unpacked_loop { start := 0#usize, «end» := i1 } b out true
  if fine
  then ok (some out1)
  else ok none

end ogive
