-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::field::packed_len]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.packed_len (n : Std.Usize) : Result Std.Usize := do
  let i ← core.num.Usize.div_ceil n 2#usize
  n + i

/-- [varve::field::P]
    Source: 'varve/src/field.rs' -/
@[global_simps, irreducible] def _root_.varve.field.P : Std.U32 := 3329#u32

/-- [varve::field::unpack]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.unpack_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) (largest : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × Std.U16) ((alloc.vec.Vec Std.U16) × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, largest))
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Slice.index_usize bytes i1
    let x ← lift (UScalar.cast .U16 i2)
    let i3 ← 3#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize bytes i4
    let y ← lift (UScalar.cast .U16 i5)
    let i6 ← 3#usize * i
    let i7 ← i6 + 2#usize
    let i8 ← Slice.index_usize bytes i7
    let z ← lift (UScalar.cast .U16 i8)
    let i9 ← lift (y &&& 15#u16)
    let i10 ← i9 <<< 8#i32
    let a ← lift (x ||| i10)
    let i11 ← y >>> 4#i32
    let i12 ← z <<< 4#i32
    let b ← lift (i11 ||| i12)
    let i13 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 largest a
    let largest1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 i13 b
    let out1 ← alloc.vec.Vec.push out a
    let out2 ← alloc.vec.Vec.push out1 b
    ok (cont (iter1, out2, largest1))

/-- [varve::field::unpack]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.unpack_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec Std.U16) (largest : Std.U16) :
  Result ((alloc.vec.Vec Std.U16) × Std.U16)
  := do
  loop
    (fun (iter1, out1, largest1) => field.unpack_loop.body bytes iter1 out1
      largest1)
    (iter, out, largest)

/-- [varve::field::unpack]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.unpack
  (bytes : Slice Std.U8) (n : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let i := Slice.len bytes
  let i1 ← field.packed_len n
  if i != i1
  then ok none
  else
    let out := alloc.vec.Vec.with_capacity Std.U16 n
    let i2 ← n / 2#usize
    let (out1, largest) ←
      field.unpack_loop { start := 0#usize, «end» := i2 } bytes out 0#u16
    let i3 ← n % 2#usize
    let (out2, largest1) ←
      if i3 = 1#usize
      then
        do
        let i4 := Slice.len bytes
        let i5 ← i4 - 2#usize
        let i6 ← Slice.index_usize bytes i5
        let i7 ← lift (UScalar.cast .U16 i6)
        let i8 := Slice.len bytes
        let i9 ← i8 - 1#usize
        let i10 ← Slice.index_usize bytes i9
        let i11 ← lift (UScalar.cast .U16 i10)
        let i12 ← i11 <<< 8#i32
        let a ← lift (i7 ||| i12)
        let largest2 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 largest a
        let out3 ← alloc.vec.Vec.push out1 a
        ok (out3, largest2)
      else ok (out1, largest)
    let i4 ← lift (UScalar.cast .U32 largest1)
    if i4 < field.P
    then ok (some out2)
    else ok none

/-- [varve::field::equal]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.equal_loop.body
  (a : Slice Std.U16) (b : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (difference : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done difference)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let difference1 ← lift (difference ||| i3)
    ok (cont (iter1, difference1))

/-- [varve::field::equal]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U16)
  (b : Slice Std.U16) (difference : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, difference1) => field.equal_loop.body a b iter1 difference1)
    (iter, difference)

/-- [varve::field::equal]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.equal (a : Slice Std.U16) (b : Slice Std.U16) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let difference ←
      field.equal_loop { start := 0#usize, «end» := i2 } a b 0#u16
    ok (difference = 0#u16)

/-- [varve::field::reduce]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.reduce (x : Std.U32) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← lift (core.num.U64.wrapping_mul i 2642262848#u64)
  let i2 ← i1 >>> 43#i32
  let t ← lift (UScalar.cast .U32 i2)
  let i3 ← lift (core.num.U32.wrapping_mul t field.P)
  let i4 ← lift (core.num.U32.wrapping_sub x i3)
  let r ← lift (core.num.U32.wrapping_sub i4 field.P)
  let i5 ← r >>> 31#i32
  let i6 ← lift (core.num.U32.wrapping_sub 0#u32 i5)
  let i7 ← lift (field.P &&& i6)
  let i8 ← lift (core.num.U32.wrapping_add r i7)
  ok (UScalar.cast .U16 i8)

/-- [varve::field::add_assign]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.add_assign_loop.body
  (b : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← Slice.index_usize b i
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← lift (core.num.U32.wrapping_add i2 i4)
    let i6 ← field.reduce i5
    let s ← Slice.update a i i6
    ok (cont (iter1, s))

/-- [varve::field::add_assign]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.add_assign_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U16)
  (b : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, a1) => field.add_assign_loop.body b iter1 a1)
    (iter, a)

/-- [varve::field::add_assign]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.add_assign
  (a : Slice Std.U16) (b : Slice Std.U16) : Result (Slice Std.U16) := do
  let i := Slice.len a
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U16) b { «end» := i }
  let i1 := Slice.len a
  field.add_assign_loop { start := 0#usize, «end» := i1 } a b1

/-- [varve::field::add_scaled]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.add_scaled_loop.body
  (w : Std.U16) (row : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← lift (UScalar.cast .U32 w)
    let i3 ← Slice.index_usize row i
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← lift (core.num.U32.wrapping_mul i2 i4)
    let i6 ← lift (core.num.U32.wrapping_add i1 i5)
    let s ← Slice.update sums i i6
    ok (cont (iter1, s))

/-- [varve::field::add_scaled]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32) (w : Std.U16)
  (row : Slice Std.U16) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1) => field.add_scaled_loop.body w row iter1 sums1)
    (iter, sums)

/-- [varve::field::add_scaled]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.add_scaled
  (sums : Slice Std.U32) (w : Std.U16) (row : Slice Std.U16) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len sums
  let row1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U16) row { «end» := i }
  let i1 := Slice.len sums
  field.add_scaled_loop { start := 0#usize, «end» := i1 } sums w row1

/-- [varve::field::hankel]: loop body 1:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.hankel_loop0_loop0.body
  {R : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U32 R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32 R))
    (Array Std.U32 R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Array.index_usize sums i
    let i2 ← field.reduce i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let a ← Array.update sums i i3
    ok (cont (iter1, a))

/-- [varve::field::hankel]: loop 1:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.hankel_loop0_loop0
  {R : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U32 R) :
  Result (Array Std.U32 R)
  := do
  loop
    (fun (iter1, sums1) => field.hankel_loop0_loop0.body iter1 sums1)
    (iter, sums)

/-- [varve::field::hankel]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.hankel_loop0.body
  {R : Std.Usize} (g : Slice Std.U16) (x : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U32 R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32 R))
    (Array Std.U32 R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut sums)
    let i ← Slice.index_usize x j
    let i1 ← j + R
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) g { start := j, «end» := i1 }
    let s2 ← field.add_scaled s i s1
    let i2 ← j % 256#usize
    if i2 = 255#usize
    then
      let sums1 := to_slice_mut_back s2
      let sums2 ←
        field.hankel_loop0_loop0 { start := 0#usize, «end» := R } sums1
      ok (cont (iter1, sums2))
    else let sums1 := to_slice_mut_back s2
         ok (cont (iter1, sums1))

/-- [varve::field::hankel]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.hankel_loop0
  {R : Std.Usize} (iter : core.ops.range.Range Std.Usize) (g : Slice Std.U16)
  (x : Slice Std.U16) (sums : Array Std.U32 R) :
  Result (Array Std.U32 R)
  := do
  loop
    (fun (iter1, sums1) => field.hankel_loop0.body g x iter1 sums1)
    (iter, sums)

/-- [varve::field::hankel]: loop body 2:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.hankel_loop1.body
  {R : Std.Usize} (sums : Array Std.U32 R)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U16 R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16 R))
    (Array Std.U16 R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize sums i
    let i2 ← field.reduce i1
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [varve::field::hankel]: loop 2:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.hankel_loop1
  {R : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U32 R) (out : Array Std.U16 R) :
  Result (Array Std.U16 R)
  := do
  loop
    (fun (iter1, out1) => field.hankel_loop1.body sums iter1 out1)
    (iter, out)

/-- [varve::field::hankel]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.hankel
  (R : Std.Usize) (g : Slice Std.U16) (x : Slice Std.U16) :
  Result (Array Std.U16 R)
  := do
  let sums := Array.repeat R 0#u32
  let i := Slice.len x
  let sums1 ← field.hankel_loop0 { start := 0#usize, «end» := i } g x sums
  let out := Array.repeat R 0#u16
  field.hankel_loop1 { start := 0#usize, «end» := R } sums1 out

/-- [varve::field::first]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.first_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i => let out1 ← alloc.vec.Vec.push out i
              ok (cont (iter1, out1))

/-- [varve::field::first]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.first_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => field.first_loop.body iter1 out1)
    (iter, out)

/-- [varve::field::first]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.first (n : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize n
  field.first_loop { start := 0#usize, «end» := n } out

/-- [varve::field::mul]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.mul (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← lift (UScalar.cast .U32 b)
  let i2 ← i * i1
  field.reduce i2

/-- [varve::field::inverse]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.inverse_loop.body
  (a : Std.U16) (iter : core.ops.range.Range Std.U32) (result : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done result)
  | some bit =>
    let result1 ← field.mul result result
    let i ← field.P - 2#u32
    let i1 ← 11#u32 - bit
    let i2 ← i >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then let result2 ← field.mul result1 a
         ok (cont (iter1, result2))
    else ok (cont (iter1, result1))

/-- [varve::field::inverse]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.inverse_loop
  (iter : core.ops.range.Range Std.U32) (a : Std.U16) (result : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, result1) => field.inverse_loop.body a iter1 result1)
    (iter, result)

/-- [varve::field::inverse]:
    Source: 'varve/src/field.rs' -/
@[reducible]
def _root_.varve.field.inverse (a : Std.U16) : Result Std.U16 := do
  field.inverse_loop { start := 0#u32, «end» := 12#u32 } a 1#u16

/-- [varve::field::sub]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.sub (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← i + field.P
  let i2 ← lift (UScalar.cast .U32 b)
  let i3 ← i1 - i2
  field.reduce i3

/-- [varve::field::weights]: loop body 1:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.weights_loop0_loop0.body
  (xs : Slice Std.U16) («at» : Std.U16) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (above : Std.U16) (below : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16 × Std.U16)
    (Std.U16 × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some l =>
    if l != i
    then
      let i1 ← Slice.index_usize xs l
      let i2 ← field.sub «at» i1
      let above1 ← field.mul above i2
      let i3 ← Slice.index_usize xs i
      let i4 ← Slice.index_usize xs l
      let i5 ← field.sub i3 i4
      let below1 ← field.mul below i5
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [varve::field::weights]: loop 1:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (xs : Slice Std.U16) («at» : Std.U16)
  (i : Std.Usize) (above : Std.U16) (below : Std.U16) :
  Result (Std.U16 × Std.U16)
  := do
  loop
    (fun (iter1, above1, below1) => field.weights_loop0_loop0.body xs «at» i
      iter1 above1 below1)
    (iter, above, below)

/-- [varve::field::weights]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.weights_loop0.body
  (xs : Slice Std.U16) («at» : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := Slice.len xs
    let (above, below) ←
      field.weights_loop0_loop0 { start := 0#usize, «end» := i1 } xs «at» i
        1#u16 1#u16
    let i2 ← field.inverse below
    let i3 ← field.mul above i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [varve::field::weights]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (xs : Slice Std.U16) («at» : Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => field.weights_loop0.body xs «at» iter1 out1)
    (iter, out)

/-- [varve::field::weights]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.weights
  (xs : Slice Std.U16) («at» : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let i := Slice.len xs
  let out := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 := Slice.len xs
  field.weights_loop0 { start := 0#usize, «end» := i1 } xs «at» out

/-- [varve::field::BLOCK]
    Source: 'varve/src/field.rs' -/
@[global_simps, irreducible] def _root_.varve.field.BLOCK : Std.Usize := 1024#usize

/-- [varve::field::combine]: loop body 1:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.combine_loop0_loop0.body
  (weights : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (which : Slice Std.Usize) («from» : Std.Usize) (done1 : Std.Usize)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U32 1024#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    1024#usize)) (Array Std.U32 1024#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) sums
        { «end» := n }
    let i ← Slice.index_usize weights k
    let i1 ← Slice.index_usize which k
    let v ← Slice.index_usize rows i1
    let i2 ← «from» + done1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U16) v { start := i2 }
    let s2 ← field.add_scaled s i s1
    let sums1 := index_mut_back s2
    ok (cont (iter1, sums1))

/-- [varve::field::combine]: loop 1:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.combine_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (which : Slice Std.Usize)
  («from» : Std.Usize) (done1 : Std.Usize) (n : Std.Usize)
  (sums : Array Std.U32 1024#usize) :
  Result (Array Std.U32 1024#usize)
  := do
  loop
    (fun (iter1, sums1) => field.combine_loop0_loop0.body weights rows which
      «from» done1 n iter1 sums1)
    (iter, sums)

/-- [varve::field::combine]: loop body 2:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.combine_loop0_loop1.body
  (sums : Array Std.U32 1024#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize sums i
    let i2 ← field.reduce i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [varve::field::combine]: loop 2:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.combine_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16)
  (sums : Array Std.U32 1024#usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => field.combine_loop0_loop1.body sums iter1 out1)
    (iter, out)

/-- [varve::field::combine]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.combine_loop0.body
  (weights : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (which : Slice Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U16) (done1 : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U16) × Std.Usize) (alloc.vec.Vec
    Std.U16))
  := do
  if done1 < len
  then
    let i ← len - done1
    let n ← if i < field.BLOCK
            then len - done1
            else ok field.BLOCK
    let sums := Array.repeat 1024#usize 0#u32
    let i1 := Slice.len which
    let sums1 ←
      field.combine_loop0_loop0 { start := 0#usize, «end» := i1 } weights rows
        which «from» done1 n sums
    let out1 ←
      field.combine_loop0_loop1 { start := 0#usize, «end» := n } out sums1
    let done2 ← done1 + n
    ok (cont (out1, done2))
  else ok (done out)

/-- [varve::field::combine]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.combine_loop0
  (weights : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (which : Slice Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U16) (done1 : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (out1, done2) => field.combine_loop0.body weights rows which «from»
      len out1 done2)
    (out, done1)

/-- [varve::field::combine]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.combine
  (weights : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (which : Slice Std.Usize) («from» : Std.Usize) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U16 len
  field.combine_loop0 weights rows which «from» len out 0#usize

/-- [varve::field::pack]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.pack_loop.body
  (values : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let a ← Slice.index_usize values i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let b ← Slice.index_usize values i3
    let i4 ← lift (UScalar.cast .U8 a)
    let out1 ← alloc.vec.Vec.push out i4
    let i5 ← a >>> 8#i32
    let i6 ← lift (UScalar.cast .U8 i5)
    let i7 ← b <<< 4#i32
    let i8 ← lift (UScalar.cast .U8 i7)
    let i9 ← lift (i6 ||| i8)
    let out2 ← alloc.vec.Vec.push out1 i9
    let i10 ← b >>> 4#i32
    let i11 ← lift (UScalar.cast .U8 i10)
    let out3 ← alloc.vec.Vec.push out2 i11
    ok (cont (iter1, out3))

/-- [varve::field::pack]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.pack_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => field.pack_loop.body values iter1 out1)
    (iter, out)

/-- [varve::field::pack]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.pack
  (values : Slice Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let i1 ← i / 2#usize
  let out1 ← field.pack_loop { start := 0#usize, «end» := i1 } values out
  let i2 := Slice.len values
  let i3 ← i2 % 2#usize
  if i3 = 1#usize
  then
    let i4 := Slice.len values
    let i5 ← i4 - 1#usize
    let a ← Slice.index_usize values i5
    let i6 ← lift (UScalar.cast .U8 a)
    let out2 ← alloc.vec.Vec.push out1 i6
    let i7 ← a >>> 8#i32
    let i8 ← lift (UScalar.cast .U8 i7)
    alloc.vec.Vec.push out2 i8
  else ok out1

/-- [varve::field::sub_assign]: loop body 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop_body]
def _root_.varve.field.sub_assign_loop.body
  (b : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← lift (core.num.U32.wrapping_add i2 field.P)
    let i4 ← Slice.index_usize b i
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← lift (core.num.U32.wrapping_sub i3 i5)
    let i7 ← field.reduce i6
    let s ← Slice.update a i i7
    ok (cont (iter1, s))

/-- [varve::field::sub_assign]: loop 0:
    Source: 'varve/src/field.rs' -/
@[rust_loop]
def _root_.varve.field.sub_assign_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U16)
  (b : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, a1) => field.sub_assign_loop.body b iter1 a1)
    (iter, a)

/-- [varve::field::sub_assign]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.sub_assign
  (a : Slice Std.U16) (b : Slice Std.U16) : Result (Slice Std.U16) := do
  let i := Slice.len a
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U16) b { «end» := i }
  let i1 := Slice.len a
  field.sub_assign_loop { start := 0#usize, «end» := i1 } a b1

/-- [varve::field::add]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.add (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← lift (UScalar.cast .U32 b)
  let i2 ← i + i1
  field.reduce i2

/-- [varve::field::through]:
    Source: 'varve/src/field.rs' -/
def _root_.varve.field.through
  (xs : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize)
  («at» : Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let v ← field.weights xs «at»
  let s := alloc.vec.Vec.deref v
  let i := Slice.len xs
  let v1 ← field.first i
  let s1 := alloc.vec.Vec.deref v1
  field.combine s rows s1 0#usize len

end varve
