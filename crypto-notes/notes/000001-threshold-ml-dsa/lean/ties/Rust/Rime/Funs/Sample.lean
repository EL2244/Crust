-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::sample::keep_poly]: loop body 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop_body]
def _root_.rime.sample.keep_poly_loop.body
  (mask : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (p : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← lift (i1 &&& mask)
    let a ← Array.update p i i2
    ok (cont (iter1, a))

/-- [rime::sample::keep_poly]: loop 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop]
def _root_.rime.sample.keep_poly_loop
  (iter : core.ops.range.Range Std.Usize) (mask : Std.I32)
  (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, p1) => sample.keep_poly_loop.body mask iter1 p1)
    (iter, p)

/-- [rime::sample::keep_poly]:
    Source: 'rime/src/sample.rs' -/
@[reducible]
def _root_.rime.sample.keep_poly
  (mask : Std.I32) (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  sample.keep_poly_loop { start := 0#usize, «end» := 256#usize } mask p

/-- [rime::sample::keep]: loop body 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop_body]
def _root_.rime.sample.keep_loop.body
  (mask : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize x l
    let a1 ← sample.keep_poly mask a
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [rime::sample::keep]: loop 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop]
def _root_.rime.sample.keep_loop
  (iter : core.ops.range.Range Std.Usize) (mask : Std.I32)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, x1) => sample.keep_loop.body mask iter1 x1)
    (iter, x)

/-- [rime::sample::keep]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.keep
  (mask : Std.I32) (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len x
  sample.keep_loop { start := 0#usize, «end» := i } mask x

/-- [rime::sample::gaussian]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.gaussian
  (level : params.Level) (shape : gauss.Shape) (key : Array Std.U8 32#usize)
  (purpose : Std.U8) (label : Array Std.U8 64#usize) :
  Result ((wipe.Wiped arith.Pair) × Bool)
  := do
  let i ← gauss.Shape.blocks shape
  let blocks ← hash.f key purpose 0#u32 i label
  let out ← arith.zero level
  let s := alloc.vec.Vec.deref blocks
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.one)
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out.two)
  let (good, s3, s4) ← gauss.Shape.sample shape s s1 s2
  let i1 ← lift (core.convert.num.FromI32Bool.from good)
  let i2 ← core.num.I32.wrapping_neg i1
  let mask ← core.hint.black_box i2
  let v := deref_mut_back s3
  let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v)
  let s6 ← sample.keep mask s5
  let v1 := deref_mut_back1 s4
  let (s7, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v1)
  let s8 ← sample.keep mask s7
  let v2 := deref_mut_back2 s6
  let v3 := deref_mut_back3 s8
  ok ({ one := v2, two := v3 }, good)

/-- [rime::sample::below]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.below (a : Std.I32) (b : Std.I32) : Result Std.I32 := do
  let i ← lift (core.num.I32.wrapping_sub a b)
  i >>> 31#i32

/-- [rime::sample::coefficient]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.coefficient (eta : Std.I32) (v : Std.I32) : Result Std.I32 := do
  if eta = 2#i32
  then
    let i ← sample.below v 5#i32
    let i1 ← lift (~~~ i)
    let i2 ← lift (5#i32 &&& i1)
    let i3 ← v - i2
    let i4 ← sample.below v 10#i32
    let i5 ← lift (~~~ i4)
    let i6 ← lift (5#i32 &&& i5)
    let i7 ← i3 - i6
    2#i32 - i7
  else 4#i32 - v

/-- [rime::sample::place]: loop body 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop_body]
def _root_.rime.sample.place_loop.body
  (places : Array Std.U8 256#usize) (here : Std.U8) (v : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (kept : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (Array Std.U8 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some j =>
    let i ← Array.index_usize places j
    let i1 ← lift (core.convert.num.FromU8Bool.from (i = here))
    let i2 ← lift (core.num.U8.wrapping_sub 0#u8 i1)
    let i3 ← lift (v &&& i2)
    let i4 ← Array.index_usize kept j
    let i5 ← lift (i4 ||| i3)
    let a ← Array.update kept j i5
    ok (cont (iter1, a))

/-- [rime::sample::place]: loop 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop]
def _root_.rime.sample.place_loop
  (iter : core.ops.range.Range Std.Usize) (kept : Array Std.U8 256#usize)
  (places : Array Std.U8 256#usize) (here : Std.U8) (v : Std.U8) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, kept1) => sample.place_loop.body places here v iter1 kept1)
    (iter, kept)

/-- [rime::sample::place]:
    Source: 'rime/src/sample.rs' -/
@[reducible]
def _root_.rime.sample.place
  (kept : Array Std.U8 256#usize) (places : Array Std.U8 256#usize)
  (here : Std.U8) (v : Std.U8) :
  Result (Array Std.U8 256#usize)
  := do
  sample.place_loop { start := 0#usize, «end» := 256#usize } kept places here v

/-- [rime::sample::places]: loop body 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop_body]
def _root_.rime.sample.places_loop.body
  (iter : core.ops.range.Range Std.Usize) (o : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (Array Std.U8 256#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some j =>
    let i ← lift (UScalar.cast .U8 j)
    let a ← Array.update o j i
    ok (cont (iter1, a))

/-- [rime::sample::places]: loop 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop]
def _root_.rime.sample.places_loop
  (iter : core.ops.range.Range Std.Usize) (o : Array Std.U8 256#usize) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, o1) => sample.places_loop.body iter1 o1)
    (iter, o)

/-- [rime::sample::places]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.places : Result (Array Std.U8 256#usize) := do
  let o := Array.repeat 256#usize 0#u8
  sample.places_loop { start := 0#usize, «end» := 256#usize } o

/-- [rime::sample::bounded_poly]: loop body 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop_body]
def _root_.rime.sample.bounded_poly_loop0.body
  (eta : Std.I32) (blocks : Slice (Array Std.U8 136#usize))
  (places : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (kept : Array Std.U8 256#usize) (count : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize) × Std.I32) ((Array Std.U8 256#usize) × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kept, count))
  | some i =>
    let i1 ← i / 272#usize
    let i2 ← i % 272#usize
    let i3 ← i2 / 2#usize
    let a ← Slice.index_usize blocks i1
    let i4 ← Array.index_usize a i3
    let i5 ← i % 2#usize
    let i6 ← 4#usize * i5
    let i7 ← i4 >>> i6
    let v ← lift (i7 &&& 15#u8)
    let i8 ← lift (UScalar.hcast .I32 v)
    let i9 ← if eta = 2#i32
             then ok 15#i32
             else ok 9#i32
    let i10 ← sample.below i8 i9
    let keep ← core.hint.black_box i10
    let i11 ← lift (IScalar.hcast .U8 count)
    let i12 ← sample.below count 256#i32
    let i13 ← lift (keep &&& i12)
    let i14 ← lift (IScalar.hcast .U8 i13)
    let i15 ← lift (v &&& i14)
    let kept1 ← sample.place kept places i11 i15
    let count1 ← lift (core.num.I32.wrapping_sub count keep)
    ok (cont (iter1, kept1, count1))

/-- [rime::sample::bounded_poly]: loop 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop]
def _root_.rime.sample.bounded_poly_loop0
  (iter : core.ops.range.Range Std.Usize) (eta : Std.I32)
  (blocks : Slice (Array Std.U8 136#usize)) (kept : Array Std.U8 256#usize)
  (places : Array Std.U8 256#usize) (count : Std.I32) :
  Result ((Array Std.U8 256#usize) × Std.I32)
  := do
  loop
    (fun (iter1, kept1, count1) => sample.bounded_poly_loop0.body eta blocks
      places iter1 kept1 count1)
    (iter, kept, count)

/-- [rime::sample::bounded_poly]: loop body 1:
    Source: 'rime/src/sample.rs' -/
@[rust_loop_body]
def _root_.rime.sample.bounded_poly_loop1.body
  (eta : Std.I32) (kept : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize kept j
    let i1 ← lift (UScalar.hcast .I32 i)
    let i2 ← sample.coefficient eta i1
    let a ← Array.update out j i2
    ok (cont (iter1, a))

/-- [rime::sample::bounded_poly]: loop 1:
    Source: 'rime/src/sample.rs' -/
@[rust_loop]
def _root_.rime.sample.bounded_poly_loop1
  (iter : core.ops.range.Range Std.Usize) (eta : Std.I32)
  (out : Array Std.I32 256#usize) (kept : Array Std.U8 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, out1) => sample.bounded_poly_loop1.body eta kept iter1 out1)
    (iter, out)

/-- [rime::sample::bounded_poly]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.bounded_poly
  (eta : Std.I32) (blocks : Slice (Array Std.U8 136#usize))
  (out : Array Std.I32 256#usize) :
  Result (Bool × (Array Std.I32 256#usize))
  := do
  let kept := Array.repeat 256#usize 0#u8
  let places ← sample.places
  let (kept1, count) ←
    sample.bounded_poly_loop0 { start := 0#usize, «end» := 1088#usize } eta
      blocks kept places 0#i32
  let out1 ←
    sample.bounded_poly_loop1 { start := 0#usize, «end» := 256#usize } eta out
      kept1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) kept1
  ok (decide (count >= 256#i32), out1)

/-- [rime::sample::bounded_part]: loop body 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop_body]
def _root_.rime.sample.bounded_part_loop.body
  (eta : Std.I32) (blocks : Slice (Array Std.U8 136#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize)) × Bool) (Bool × (Slice (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, out))
  | some l =>
    let i ← 4#usize * l
    let i1 ← 4#usize * l
    let i2 ← i1 + 4#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U8 136#usize)) blocks { start := i, «end» := i2 }
    let (a, index_mut_back) ← Slice.index_mut_usize out l
    let (b, a1) ← sample.bounded_poly eta s a
    let s1 := index_mut_back a1
    ok (cont (iter1, s1, good && b))

/-- [rime::sample::bounded_part]: loop 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop]
def _root_.rime.sample.bounded_part_loop
  (iter : core.ops.range.Range Std.Usize) (eta : Std.I32)
  (blocks : Slice (Array Std.U8 136#usize))
  (out : Slice (Array Std.I32 256#usize)) (good : Bool) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, out1, good1) => sample.bounded_part_loop.body eta blocks iter1
      out1 good1)
    (iter, out, good)

/-- [rime::sample::bounded_part]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.bounded_part
  (eta : Std.I32) (blocks : Slice (Array Std.U8 136#usize))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i := Slice.len out
  sample.bounded_part_loop { start := 0#usize, «end» := i } eta blocks out true

/-- [rime::sample::bounded]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.bounded
  (level : params.Level) (key : Array Std.U8 32#usize)
  (label : Array Std.U8 64#usize) :
  Result ((wipe.Wiped arith.Pair) × Bool)
  := do
  let i ← level.l + level.k
  let i1 ← 4#usize * i
  let blocks ← hash.f key frame.PIECE 0#u32 i1 label
  let out ← arith.zero level
  let i2 ← 4#usize * level.l
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.U8 136#usize)) blocks { «end» := i2 }
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.one)
  let (one, s2) ← sample.bounded_part level.eta s s1
  let i3 ← 4#usize * level.l
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Array
      Std.U8 136#usize)) blocks { start := i3 }
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out.two)
  let (two, s5) ← sample.bounded_part level.eta s3 s4
  let v := deref_mut_back s2
  let v1 := deref_mut_back1 s5
  ok ({ one := v, two := v1 }, one && two)

/-- [rime::sample::half]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.half
  (b : Array Std.U8 136#usize) («at» : Std.Usize) : Result Std.I64 := do
  let i ← Array.index_usize b «at»
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← «at» + 1#usize
  let i3 ← Array.index_usize b i2
  let i4 ← lift (UScalar.hcast .I64 i3)
  let i5 ← 1#i64 <<< 8#i32
  let i6 ← i4 * i5
  let i7 ← i1 + i6
  let i8 ← «at» + 2#usize
  let i9 ← Array.index_usize b i8
  let i10 ← lift (UScalar.hcast .I64 i9)
  let i11 ← 1#i64 <<< 16#i32
  let i12 ← i10 * i11
  let i13 ← i7 + i12
  let i14 ← «at» + 3#usize
  let i15 ← Array.index_usize b i14
  let i16 ← lift (UScalar.hcast .I64 i15)
  let i17 ← 1#i64 <<< 24#i32
  let i18 ← i16 * i17
  let i19 ← i13 + i18
  let i20 ← «at» + 4#usize
  let i21 ← Array.index_usize b i20
  let i22 ← lift (UScalar.hcast .I64 i21)
  let i23 ← 1#i64 <<< 32#i32
  let i24 ← i22 * i23
  i19 + i24

/-- [rime::sample::HIGH]
    Source: 'rime/src/sample.rs' -/
@[global_simps, irreducible]
def _root_.rime.sample.HIGH : Result Std.I64 := do let i ← 1#i64 <<< 40#i32
                                                   i % 8380417#i64

/-- [rime::sample::value]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.value
  (blocks : Slice (Array Std.U8 136#usize)) (p : Std.Usize) :
  Result Std.I32
  := do
  let i ← p / 13#usize
  let b ← Slice.index_usize blocks i
  let i1 ← p % 13#usize
  let «at» ← 10#usize * i1
  let i2 ← sample.half b «at»
  let i3 ← «at» + 5#usize
  let i4 ← sample.half b i3
  let i5 ← arith.freeze64 i4
  let i6 ← lift (IScalar.cast .I64 i5)
  let i7 ← sample.HIGH
  let i8 ← i6 * i7
  let i9 ← i2 + i8
  arith.freeze64 i9

/-- [rime::sample::add_poly]: loop body 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop_body]
def _root_.rime.sample.add_poly_loop.body
  (blocks : Slice (Array Std.U8 136#usize)) (l : Std.Usize) (sign : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (acc : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← Array.index_usize acc i
    let i2 ← 256#usize * l
    let i3 ← i2 + i
    let i4 ← sample.value blocks i3
    let i5 ← sign * i4
    let i6 ← i1 + i5
    let i7 ← fips.freeze i6
    let a ← Array.update acc i i7
    ok (cont (iter1, a))

/-- [rime::sample::add_poly]: loop 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop]
def _root_.rime.sample.add_poly_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) (l : Std.Usize) (sign : Std.I32)
  (acc : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, acc1) => sample.add_poly_loop.body blocks l sign iter1 acc1)
    (iter, acc)

/-- [rime::sample::add_poly]:
    Source: 'rime/src/sample.rs' -/
@[reducible]
def _root_.rime.sample.add_poly
  (blocks : Slice (Array Std.U8 136#usize)) (l : Std.Usize) (sign : Std.I32)
  (acc : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  sample.add_poly_loop { start := 0#usize, «end» := 256#usize } blocks l sign
    acc

/-- [rime::sample::add_mask]: loop body 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop_body]
def _root_.rime.sample.add_mask_loop.body
  (sign : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.I32 256#usize))
  (blocks : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))) (Slice
    (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let s := alloc.vec.Vec.deref blocks
    let (a, index_mut_back) ← Slice.index_mut_usize z l
    let a1 ← sample.add_poly s l sign a
    let s1 := index_mut_back a1
    ok (cont (iter1, s1, blocks))

/-- [rime::sample::add_mask]: loop 0:
    Source: 'rime/src/sample.rs' -/
@[rust_loop]
def _root_.rime.sample.add_mask_loop
  (iter : core.ops.range.Range Std.Usize) (sign : Std.I32)
  (z : Slice (Array Std.I32 256#usize))
  (blocks : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, z1, blocks1) => sample.add_mask_loop.body sign iter1 z1
      blocks1)
    (iter, z, blocks)

/-- [rime::sample::add_mask]:
    Source: 'rime/src/sample.rs' -/
def _root_.rime.sample.add_mask
  (key : Array Std.U8 32#usize) (first : Std.U32)
  (label : Array Std.U8 64#usize) (sign : Std.I32)
  (z : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len z
  let i1 ← 256#usize * i
  let i2 ← core.num.Usize.div_ceil i1 13#usize
  let blocks ← hash.f key frame.MASK first i2 label
  let i3 := Slice.len z
  sample.add_mask_loop { start := 0#usize, «end» := i3 } sign z blocks

end rime
