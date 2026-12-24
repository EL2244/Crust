-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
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

/-- [ogive::digits::width]: loop body 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop_body]
def _root_.ogive.digits.width_loop.body
  (l : Std.U32) (iter : core.ops.range.Range Std.Usize) (power : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done power)
  | some _ =>
    let i ← lift (core.convert.num.FromU64U32.from l)
    let power1 ← power * i
    ok (cont (iter1, power1))

/-- [ogive::digits::width]: loop 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop]
def _root_.ogive.digits.width_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.U32) (power : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, power1) => digits.width_loop.body l iter1 power1)
    (iter, power)

/-- [ogive::digits::width]:
    Source: 'ogive/src/digits.rs' -/
def _root_.ogive.digits.width (l : Std.U32) (count : Std.Usize) : Result Std.Usize := do
  let power ← digits.width_loop { start := 0#usize, «end» := count } l 1#u64
  let i ← power - 1#u64
  let i1 ← lift (core.num.U64.leading_zeros i)
  let i2 ← lift (UScalar.cast .Usize i1)
  64#usize - i2

/-- [ogive::digits::group]:
    Source: 'ogive/src/digits.rs' -/
def _root_.ogive.digits.group (l : Std.U32) : Result Std.Usize := do
  if l = 22#u32
  then ok 13#usize
  else ok 5#usize

/-- [ogive::digits::digit_bits]:
    Source: 'ogive/src/digits.rs' -/
def _root_.ogive.digits.digit_bits (l : Std.U32) : Result Std.Usize := do
  let g ← digits.group l
  let i ← params.HALF_W
  let i1 ← i / g
  let i2 ← digits.width l g
  let i3 ← i1 * i2
  let i4 ← params.HALF_W
  let i5 ← i4 % g
  let i6 ← digits.width l i5
  i3 + i6

/-- [ogive::digits::HIGH]
    Source: 'ogive/src/digits.rs' -/
@[global_simps, irreducible]
def _root_.ogive.digits.HIGH : Result Std.Usize := do let i ← params.HALF_W
                                                      i / 2#usize

/-- [ogive::digits::len]:
    Source: 'ogive/src/digits.rs' -/
def _root_.ogive.digits.len (l : Std.U32) : Result Std.Usize := do
  let i ← digits.digit_bits l
  let i1 ← core.num.Usize.div_ceil i 8#usize
  let i2 ← digits.HIGH
  i2 + i1

/-- [ogive::digits::digits]: loop body 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop_body]
def _root_.ogive.digits.digits_loop.body
  (l : Std.U32) (b : Slice Std.U8) (top : Std.U32) (inverse : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U16)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16) ×
    Std.Usize) ((Slice Std.U16) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some x =>
    let i ← Slice.index_usize b x
    let byte ← lift (core.convert.num.FromU32U8.from i)
    let i1 ← lift (core.num.U32.wrapping_sub byte top)
    let i2 ← i1 >>> 31#i32
    let i3 ← ct.open core.marker.CopyU32 i2
    if i3 = 1#u32
    then
      let i4 := Slice.len out
      if «at» < i4
      then
        let i5 ← lift (core.num.U32.wrapping_mul byte inverse)
        let i6 ← i5 >>> 16#i32
        let i7 ← lift (core.num.U32.wrapping_mul i6 l)
        let digit ← lift (core.num.U32.wrapping_sub byte i7)
        let i8 ← Slice.index_usize out «at»
        let i9 ← lift (UScalar.cast .U16 digit)
        let i10 ← lift (core.num.U16.wrapping_add i8 i9)
        let s ← Slice.update out «at» i10
        let at1 ← «at» + 1#usize
        ok (cont (iter1, s, at1))
      else ok (cont (iter1, out, «at»))
    else ok (cont (iter1, out, «at»))

/-- [ogive::digits::digits]: loop 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop]
def _root_.ogive.digits.digits_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.U32) (b : Slice Std.U8)
  (out : Slice Std.U16) (top : Std.U32) (inverse : Std.U32) («at» : Std.Usize)
  :
  Result ((Slice Std.U16) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => digits.digits_loop.body l b top inverse iter1
      out1 at1)
    (iter, out, «at»)

/-- [ogive::digits::digits]:
    Source: 'ogive/src/digits.rs' -/
def _root_.ogive.digits.digits
  (l : Std.U32) (b : Slice Std.U8) (out : Slice Std.U16) :
  Result (Bool × (Slice Std.U16))
  := do
  let i ← 256#u32 / l
  let top ← i * l
  let i1 ← 65536#u32 / l
  let inverse ← i1 + 1#u32
  let i2 := Slice.len b
  let (out1, «at») ←
    digits.digits_loop { start := 0#usize, «end» := i2 } l b out top inverse
      0#usize
  let i3 := Slice.len out1
  ok (decide («at» = i3), out1)

/-- [ogive::digits::ROOM]
    Source: 'ogive/src/digits.rs' -/
@[global_simps, irreducible] def _root_.ogive.digits.ROOM : Std.Usize := 1100#usize

/-- [ogive::digits::pad]: loop body 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop_body]
def _root_.ogive.digits.pad_loop.body
  (l : Std.U32) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← p / 2#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← p % 2#usize
    let i3 ← 4#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← lift (i4 &&& 15#u8)
    let i6 ← lift (core.convert.num.FromU16U8.from i5)
    let i7 ← lift (UScalar.cast .U16 l)
    let i8 ← lift (core.num.U16.wrapping_mul i6 i7)
    let s ← Slice.update out p i8
    ok (cont (iter1, s))

/-- [ogive::digits::pad]: loop 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop]
def _root_.ogive.digits.pad_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.U32) (out : Slice Std.U16)
  (v : alloc.vec.Vec Std.U8) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, out1) => digits.pad_loop.body l v iter1 out1)
    (iter, out)

/-- [ogive::digits::pad]:
    Source: 'ogive/src/digits.rs' -/
def _root_.ogive.digits.pad
  (l : Std.U32) (stream : mldsa.keccak.Stream) (out : Slice Std.U16) :
  Result (Bool × mldsa.keccak.Stream × (Slice Std.U16))
  := do
  let i ← digits.HIGH
  let i1 ← i + digits.ROOM
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let b ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut b)
  let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
  let i2 ← params.HALF_W
  let v1 := deref_mut_back s1
  let out1 ← digits.pad_loop { start := 0#usize, «end» := i2 } l out v1
  let i3 ← digits.HIGH
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v1 { start := i3 }
  let (b1, out2) ← digits.digits l s2 out1
  ok (b1, stream1, out2)

/-- [ogive::digits::take]: loop body 1:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop_body]
def _root_.ogive.digits.take_loop0_loop0.body
  (l : Std.U32) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × Std.U64) ((alloc.vec.Vec Std.U16) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, x))
  | some _ =>
    let p := alloc.vec.Vec.len out
    let i ← lift (UScalar.cast .U16 l)
    let i1 ← p / 2#usize
    let i2 ← Slice.index_usize b i1
    let i3 ← p % 2#usize
    let i4 ← 4#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (i5 &&& 15#u8)
    let i7 ← lift (core.convert.num.FromU16U8.from i6)
    let i8 ← i * i7
    let i9 ← lift (core.convert.num.FromU64U32.from l)
    let i10 ← x % i9
    let i11 ← lift (UScalar.cast .U16 i10)
    let i12 ← i8 + i11
    let out1 ← alloc.vec.Vec.push out i12
    let i13 ← lift (core.convert.num.FromU64U32.from l)
    let x1 ← x / i13
    ok (cont (iter1, out1, x1))

/-- [ogive::digits::take]: loop 1:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop]
def _root_.ogive.digits.take_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (l : Std.U32) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U16) (x : Std.U64) :
  Result ((alloc.vec.Vec Std.U16) × Std.U64)
  := do
  loop
    (fun (iter1, out1, x1) => digits.take_loop0_loop0.body l b iter1 out1 x1)
    (iter, out, x)

/-- [ogive::digits::take]: loop body 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop_body]
def _root_.ogive.digits.take_loop0.body
  (l : Std.U32) (b : Slice Std.U8) (out : alloc.vec.Vec Std.U16)
  («from» : Std.Usize) (fine : Bool) :
  Result (ControlFlow ((alloc.vec.Vec Std.U16) × Std.Usize × Bool)
    ((alloc.vec.Vec Std.U16) × Bool))
  := do
  let i := alloc.vec.Vec.len out
  let i1 ← params.HALF_W
  if i < i1
  then
    let i2 ← digits.group l
    let i3 := alloc.vec.Vec.len out
    let i4 ← params.HALF_W
    let i5 ← i4 - i3
    let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i5
    let i6 ← digits.HIGH
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i6 }
    let i7 ← digits.width l count
    let x ← pack.bits_at s «from» i7
    let i8 ← digits.width l count
    let from1 ← «from» + i8
    let (out1, x1) ←
      digits.take_loop0_loop0 { start := 0#usize, «end» := count } l b out x
    ok (cont (out1, from1, fine && (x1 = 0#u64)))
  else ok (done (out, fine))

/-- [ogive::digits::take]: loop 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop]
def _root_.ogive.digits.take_loop0
  (l : Std.U32) (b : Slice Std.U8) (out : alloc.vec.Vec Std.U16)
  («from» : Std.Usize) (fine : Bool) :
  Result ((alloc.vec.Vec Std.U16) × Bool)
  := do
  loop
    (fun (out1, from1, fine1) => digits.take_loop0.body l b out1 from1 fine1)
    (out, «from», fine)

/-- [ogive::digits::take]:
    Source: 'ogive/src/digits.rs' -/
def _root_.ogive.digits.take
  (l : Std.U32) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let i := Slice.len b
  let i1 ← digits.len l
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← digits.HIGH
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i2 }
    let i3 ← digits.digit_bits l
    let b1 ← pack.holds_bits s i3
    if b1
    then
      let i4 ← params.HALF_W
      let out := alloc.vec.Vec.with_capacity Std.U16 i4
      let (out1, fine) ← digits.take_loop0 l b out 0#usize true
      if fine
      then ok (core.result.Result.Ok out1)
      else ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [ogive::digits::put]: loop body 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop_body]
def _root_.ogive.digits.put_loop0.body
  (v : Slice Std.U16) (d : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← 2#usize * p
    let i1 ← Slice.index_usize v i
    let i2 ← i1 / d
    let i3 ← 2#usize * p
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize v i4
    let i6 ← i5 / d
    let i7 ← 16#u16 * i6
    let i8 ← i2 + i7
    let i9 ← lift (UScalar.cast .U8 i8)
    let out1 ← alloc.vec.Vec.push out i9
    ok (cont (iter1, out1))

/-- [ogive::digits::put]: loop 0:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop]
def _root_.ogive.digits.put_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U16)
  (out : alloc.vec.Vec Std.U8) (d : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => digits.put_loop0.body v d iter1 out1)
    (iter, out)

/-- [ogive::digits::put]: loop body 2:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop_body]
def _root_.ogive.digits.put_loop1_loop0.body
  (l : Std.U32) (v : Slice Std.U16) (d : Std.U16) («at» : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize) (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← lift (core.convert.num.FromU64U32.from l)
    let i2 ← x * i1
    let i3 ← «at» + count
    let i4 ← i3 - 1#usize
    let i5 ← i4 - i
    let i6 ← Slice.index_usize v i5
    let i7 ← i6 % d
    let i8 ← lift (core.convert.num.FromU64U16.from i7)
    let x1 ← i2 + i8
    ok (cont (iter1, x1))

/-- [ogive::digits::put]: loop 2:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop]
def _root_.ogive.digits.put_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (l : Std.U32) (v : Slice Std.U16)
  (d : Std.U16) («at» : Std.Usize) (count : Std.Usize) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => digits.put_loop1_loop0.body l v d «at» count iter1 x1)
    (iter, x)

/-- [ogive::digits::put]: loop body 1:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop_body]
def _root_.ogive.digits.put_loop1.body
  (l : Std.U32) (v : Slice Std.U16) (d : Std.U16) (bits : pack.Bits)
  («at» : Std.Usize) :
  Result (ControlFlow (pack.Bits × Std.Usize) pack.Bits)
  := do
  let i ← params.HALF_W
  if «at» < i
  then
    let i1 ← digits.group l
    let i2 ← params.HALF_W
    let i3 ← i2 - «at»
    let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i3
    let x ←
      digits.put_loop1_loop0 { start := 0#usize, «end» := count } l v d «at»
        count 0#u64
    let i4 ← digits.width l count
    let bits1 ← pack.Bits.put bits x i4
    let at1 ← «at» + count
    ok (cont (bits1, at1))
  else ok (done bits)

/-- [ogive::digits::put]: loop 1:
    Source: 'ogive/src/digits.rs' -/
@[rust_loop]
def _root_.ogive.digits.put_loop1
  (l : Std.U32) (v : Slice Std.U16) (d : Std.U16) (bits : pack.Bits)
  («at» : Std.Usize) :
  Result pack.Bits
  := do
  loop
    (fun (bits1, at1) => digits.put_loop1.body l v d bits1 at1)
    (bits, «at»)

/-- [ogive::digits::put]:
    Source: 'ogive/src/digits.rs' -/
def _root_.ogive.digits.put
  (l : Std.U32) (v : Slice Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let d ← lift (UScalar.cast .U16 l)
  let i ← digits.digit_bits l
  let bits ← pack.Bits.new i
  let i1 ← digits.HIGH
  let out1 ← digits.put_loop0 { start := 0#usize, «end» := i1 } v out d
  let bits1 ← digits.put_loop1 l v d bits 0#usize
  let v1 := bits1.bytes
  let s := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

end ogive
