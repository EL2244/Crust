-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLevers.Types
import Rust.GlazeLevers.Models
import Rust.GlazeLevers.Ext
import Rust.GlazeLevers.Funs.Class
import Rust.GlazeLevers.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::matrix::SCALE]
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.matrix.SCALE : Std.U32 := 40#u32

/-- [glaze_lasting_levers::matrix::ROOM]
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.matrix.ROOM : Result Std.I128 := 1#i128 <<< 45#i32

/-- [glaze_lasting_levers::matrix::LARGEST]
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.matrix.LARGEST : Result Std.I128 := 1#i128 <<< 38#i32

/-- [glaze_lasting_levers::matrix::INDEX]
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.matrix.INDEX : Std.U32 := 11#u32

/-- [glaze_lasting_levers::matrix::RUN]
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.matrix.RUN : Std.Usize := 2048#usize

/-- [glaze_lasting_levers::matrix::starts]: loop body 1:
    Source: 'glaze/lasting-levers/src/lib.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.starts_loop0_loop0.body
  (top : Std.U32) (size : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let s ← lift (Array.to_slice glaze_lasting.matrix.sizes.SIZES)
  let i := Slice.len s
  let i1 ← i - 1#usize
  if size < i1
  then
    let i2 ← Array.index_usize glaze_lasting.matrix.sizes.SIZES size
    let i3 ← 31#u32 - matrix.INDEX
    let i4 ← top <<< i3
    if i2 <= i4
    then let size1 ← size + 1#usize
         ok (cont size1)
    else ok (done size)
  else ok (done size)

/-- [glaze_lasting_levers::matrix::starts]: loop 1:
    Source: 'glaze/lasting-levers/src/lib.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.starts_loop0_loop0
  (size : Std.Usize) (top : Std.U32) : Result Std.Usize := do
  loop
    (fun size1 => matrix.starts_loop0_loop0.body top size1)
    size

/-- [glaze_lasting_levers::matrix::starts]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.starts_loop0.body
  (iter : core.ops.range.Range Std.U32) (out : alloc.vec.Vec Std.U16)
  (size : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec Std.U16)
    × Std.Usize) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some top =>
    let size1 ← matrix.starts_loop0_loop0 size top
    let i ← lift (UScalar.cast .U16 size1)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1, size1))

/-- [glaze_lasting_levers::matrix::starts]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.starts_loop0
  (iter : core.ops.range.Range Std.U32) (out : alloc.vec.Vec Std.U16)
  (size : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1, size1) => matrix.starts_loop0.body iter1 out1 size1)
    (iter, out, size)

/-- [glaze_lasting_levers::matrix::starts]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.starts : Result (alloc.vec.Vec Std.U16) := do
  let i ← 1#usize <<< matrix.INDEX
  let out := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 ← 1#u32 <<< matrix.INDEX
  matrix.starts_loop0 { start := 0#u32, «end» := i1 } out 0#usize

/-- [glaze_lasting_levers::matrix::value]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.value_loop.body
  (high : Std.U32) (size : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← Array.index_usize glaze_lasting.matrix.sizes.SIZES size
  if i <= high
  then let size1 ← size + 1#usize
       ok (cont size1)
  else ok (done size)

/-- [glaze_lasting_levers::matrix::value]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.value_loop
  (high : Std.U32) (size : Std.Usize) : Result Std.Usize := do
  loop
    (fun size1 => matrix.value_loop.body high size1)
    size

/-- [glaze_lasting_levers::matrix::value]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.value
  (word : Std.U32) (starts : Slice Std.U16) : Result (Option Std.I16) := do
  let high ← word >>> 1#i32
  let s ← lift (Array.to_slice glaze_lasting.matrix.sizes.SIZES)
  let i := Slice.len s
  let i1 ← i - 1#usize
  let i2 ← Array.index_usize glaze_lasting.matrix.sizes.SIZES i1
  if high >= i2
  then ok none
  else
    let i3 ← 31#u32 - matrix.INDEX
    let i4 ← high >>> i3
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← Slice.index_usize starts i5
    let size ← lift (UScalar.cast .Usize i6)
    let size1 ← matrix.value_loop high size
    let i7 ← lift (word &&& 1#u32)
    if i7 = 1#u32
    then let i8 ← lift (UScalar.hcast .I16 size1)
         let i9 ← -. i8
         ok (some i9)
    else let i8 ← lift (UScalar.hcast .I16 size1)
         ok (some i8)

/-- [glaze_lasting_levers::matrix::inner]: loop body 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.inner_loop0_loop0.body
  (a : Slice Std.I16) (b : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← Slice.index_usize b i
    let i4 ← lift (IScalar.cast .I32 i3)
    let i5 ← lift (core.num.I32.wrapping_mul i2 i4)
    let sum1 ← lift (core.num.I32.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [glaze_lasting_levers::matrix::inner]: loop 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.inner_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) (a : Slice Std.I16)
  (b : Slice Std.I16) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => matrix.inner_loop0_loop0.body a b iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_levers::matrix::inner]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.inner_loop0.body
  (a : Slice Std.I16) (b : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (out : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some run =>
    let «from» ← matrix.RUN * run
    let i := Slice.len a
    let i1 ← i - «from»
    let «to» ←
      if i1 < matrix.RUN
      then ok (Slice.len a)
      else «from» + matrix.RUN
    let a1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) a { start := «from», «end» := «to» }
    let b1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) b { start := «from», «end» := «to» }
    let i2 := Slice.len a1
    let sum ←
      matrix.inner_loop0_loop0 { start := 0#usize, «end» := i2 } 0#i32 a1 b1
    let i3 ← lift (IScalar.cast .I128 sum)
    let out1 ← out + i3
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::matrix::inner]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.inner_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.I16)
  (b : Slice Std.I16) (out : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, out1) => matrix.inner_loop0.body a b iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::matrix::inner]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.inner
  (a : Slice Std.I16) (b : Slice Std.I16) : Result Std.I128 := do
  let i := Slice.len a
  let i1 ← core.num.Usize.div_ceil i matrix.RUN
  matrix.inner_loop0 { start := 0#usize, «end» := i1 } a b 0#i128

/-- [glaze_lasting_levers::matrix::product]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.product_loop.body
  (l : Slice Std.I128) (rows : Std.Usize) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i1 ← rows * i
    let i2 ← i1 + k
    let i3 ← Slice.index_usize l i2
    let i4 ← rows * j
    let i5 ← i4 + k
    let i6 ← Slice.index_usize l i5
    let i7 ← i3 * i6
    let out1 ← out + i7
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::matrix::product]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.product_loop
  (iter : core.ops.range.Range Std.Usize) (l : Slice Std.I128)
  (rows : Std.Usize) (i : Std.Usize) (j : Std.Usize) (out : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, out1) => matrix.product_loop.body l rows i j iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::matrix::product]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.matrix.product
  (l : Slice Std.I128) (rows : Std.Usize) (i : Std.Usize) (j : Std.Usize)
  (count : Std.Usize) :
  Result Std.I128
  := do
  matrix.product_loop { start := 0#usize, «end» := count } l rows i j 0#i128

/-- [glaze_lasting_levers::matrix::column]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.column_loop.body
  (a : Slice Std.I128) (rows : Std.Usize) (j : Std.Usize) (root : Std.I128)
  (l : Slice Std.I128) (i : Std.Usize) (fits : Bool) :
  Result (ControlFlow ((Slice Std.I128) × Std.Usize × Bool) (Bool × (Slice
    Std.I128)))
  := do
  if fits
  then
    if i < rows
    then
      let i1 ← rows * i
      let i2 ← i1 + j
      let i3 ← Slice.index_usize a i2
      let i4 ← matrix.product l rows i j j
      let i5 ← i3 - i4
      let entry ← i5 / root
      let i6 ← matrix.LARGEST
      let (l1, fits1) ←
        if entry > i6
        then ok (l, false)
        else
          do
          let i7 ← matrix.LARGEST
          let i8 ← -. i7
          if entry < i8
          then ok (l, false)
          else
            let i9 ← rows * i
            let i10 ← i9 + j
            let s ← Slice.update l i10 entry
            ok (s, true)
      let i7 ← i + 1#usize
      ok (cont (l1, i7, fits1))
    else ok (done (true, l))
  else ok (done (false, l))

/-- [glaze_lasting_levers::matrix::column]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.column_loop
  (a : Slice Std.I128) (l : Slice Std.I128) (rows : Std.Usize) (j : Std.Usize)
  (root : Std.I128) (i : Std.Usize) (fits : Bool) :
  Result (Bool × (Slice Std.I128))
  := do
  loop
    (fun (l1, i1, fits1) => matrix.column_loop.body a rows j root l1 i1 fits1)
    (l, i, fits)

/-- [glaze_lasting_levers::matrix::column]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.column
  (a : Slice Std.I128) (l : Slice Std.I128) (rows : Std.Usize) (j : Std.Usize)
  :
  Result (Bool × (Slice Std.I128))
  := do
  let i ← rows * j
  let i1 ← i + j
  let i2 ← Slice.index_usize a i1
  let i3 ← matrix.ROOM
  let i4 ← i2 - i3
  let i5 ← matrix.product l rows j j j
  let pivot ← i4 - i5
  if pivot <= 0#i128
  then ok (false, l)
  else
    let i6 ← lift (IScalar.hcast .U128 pivot)
    let i7 ← glaze.fixed.isqrt i6
    let root ← lift (UScalar.hcast .I128 i7)
    let i8 ← rows * j
    let i9 ← i8 + j
    let s ← Slice.update l i9 root
    let i10 ← j + 1#usize
    matrix.column_loop a s rows j root i10 true

/-- [glaze_lasting_levers::matrix::factor]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.factor_loop.body
  (a : Slice Std.I128) (rows : Std.Usize) (l : alloc.vec.Vec Std.I128)
  (j : Std.Usize) (fits : Bool) :
  Result (ControlFlow ((alloc.vec.Vec Std.I128) × Std.Usize × Bool)
    ((alloc.vec.Vec Std.I128) × Bool))
  := do
  if fits
  then
    if j < rows
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut l)
      let (fits1, s1) ← matrix.column a s rows j
      let j1 ← j + 1#usize
      let l1 := deref_mut_back s1
      ok (cont (l1, j1, fits1))
    else ok (done (l, true))
  else ok (done (l, false))

/-- [glaze_lasting_levers::matrix::factor]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.factor_loop
  (a : Slice Std.I128) (rows : Std.Usize) (l : alloc.vec.Vec Std.I128)
  (j : Std.Usize) (fits : Bool) :
  Result ((alloc.vec.Vec Std.I128) × Bool)
  := do
  loop
    (fun (l1, j1, fits1) => matrix.factor_loop.body a rows l1 j1 fits1)
    (l, j, fits)

/-- [glaze_lasting_levers::matrix::factor]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.factor
  (a : Slice Std.I128) (rows : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.I128))
  := do
  let i ← rows * rows
  let l ← alloc.vec.from_elem core.clone.CloneI128 0#i128 i
  let (l1, fits) ← matrix.factor_loop a rows l 0#usize true
  if fits
  then ok (some l1)
  else ok none

/-- [glaze_lasting_levers::matrix::dominant]: loop body 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.dominant_loop0_loop0.body
  (a : Slice Std.I128) (l : Slice Std.I128) (rows : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room)
  | some j =>
    let i1 ← rows * i
    let i2 ← i1 + j
    let i3 ← Slice.index_usize a i2
    let i4 ← matrix.product l rows i j rows
    let rest ← i3 - i4
    let rest1 ←
      if i = j
      then ok rest
      else do
           let i5 ← core.num.I128.abs rest
           -. i5
    let room1 ← room + rest1
    ok (cont (iter1, room1))

/-- [glaze_lasting_levers::matrix::dominant]: loop 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.dominant_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.I128)
  (l : Slice Std.I128) (rows : Std.Usize) (i : Std.Usize) (room : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, room1) => matrix.dominant_loop0_loop0.body a l rows i iter1
      room1)
    (iter, room)

/-- [glaze_lasting_levers::matrix::dominant]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.dominant_loop0.body
  (a : Slice Std.I128) (l : Slice Std.I128) (rows : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some i =>
    let room ←
      matrix.dominant_loop0_loop0 { start := 0#usize, «end» := rows } a l rows
        i 0#i128
    ok (cont (iter1, holds && (room >= 0#i128)))

/-- [glaze_lasting_levers::matrix::dominant]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.dominant_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.I128)
  (l : Slice Std.I128) (rows : Std.Usize) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => matrix.dominant_loop0.body a l rows iter1 holds1)
    (iter, holds)

/-- [glaze_lasting_levers::matrix::dominant]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.matrix.dominant
  (a : Slice Std.I128) (l : Slice Std.I128) (rows : Std.Usize) :
  Result Bool
  := do
  matrix.dominant_loop0 { start := 0#usize, «end» := rows } a l rows true

/-- [glaze_lasting_levers::matrix::stream]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.stream
  (class1 : class.Class) (seed : Array Std.U8 64#usize) (row : Std.Usize) :
  Result moulin_core.hash.Stream
  := do
  let b ← class.Class.hashed class1
  let s ←
    if b
    then
      ok (Array.to_slice
        (Array.make 26#usize [
          103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 101#u8, 118#u8,
          101#u8, 114#u8, 115#u8, 47#u8, 104#u8, 97#u8, 115#u8, 104#u8, 101#u8,
          100#u8, 45#u8, 109#u8, 97#u8, 116#u8, 114#u8, 105#u8, 120#u8
          ]))
    else
      ok (Array.to_slice
        (Array.make 26#usize [
          103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 101#u8, 118#u8,
          101#u8, 114#u8, 115#u8, 47#u8, 116#u8, 111#u8, 115#u8, 115#u8,
          101#u8, 100#u8, 45#u8, 109#u8, 97#u8, 116#u8, 114#u8, 105#u8, 120#u8
          ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let i ← class.Class.number class1
  let i1 ← lift (UScalar.cast .U8 row)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let a ← mldsa.keccak.Xof.digest64 x2
  let s3 ← lift (Array.to_slice a)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ s3 ]))
  moulin_core.hash.shake 136#usize s4

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::read]: loop body 2:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.read_loop0_loop0_loop0.body
  (n : Std.Usize) (starts : alloc.vec.Vec Std.U16)
  (words : Array Std.U64 68#usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (g : alloc.vec.Vec Std.I16)
  (filled : Array Std.Usize 4#usize) (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I16) × (Array Std.Usize 4#usize) × Std.Usize) ((alloc.vec.Vec Std.I16)
    × (Array Std.Usize 4#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, filled, left))
  | some x =>
    let i ← x / 2#usize
    let lane ← i % 4#usize
    let i1 ← x / 2#usize
    let i2 ← Array.index_usize words i1
    let i3 ← x % 2#usize
    let i4 ← 32#usize * i3
    let i5 ← i2 >>> i4
    let word ← lift (UScalar.cast .U32 i5)
    let s := alloc.vec.Vec.deref starts
    let o1 ← matrix.value word s
    match o1 with
    | none => ok (cont (iter1, g, filled, left))
    | some entry =>
      let i6 ← Array.index_usize filled lane
      if i6 < n
      then
        let i7 ← r + lane
        let i8 ← n * i7
        let i9 ← Array.index_usize filled lane
        let i10 ← i8 + i9
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.I16) g i10
        let i11 ← Array.index_usize filled lane
        let i12 ← i11 + 1#usize
        let a ← Array.update filled lane i12
        let left1 ← left - 1#usize
        let g1 := index_mut_back entry
        ok (cont (iter1, g1, a, left1))
      else ok (cont (iter1, g, filled, left))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::read]: loop 2:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.read_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (starts : alloc.vec.Vec Std.U16) (g : alloc.vec.Vec Std.I16)
  (words : Array Std.U64 68#usize) (r : Std.Usize)
  (filled : Array Std.Usize 4#usize) (left : Std.Usize) :
  Result ((alloc.vec.Vec Std.I16) × (Array Std.Usize 4#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, g1, filled1, left1) =>
      matrix.Matrix.read_loop0_loop0_loop0.body n starts words r iter1 g1
      filled1 left1)
    (iter, g, filled, left)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::read]: loop body 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.read_loop0_loop0.body
  (n : Std.Usize) (starts : alloc.vec.Vec Std.U16) (r : Std.Usize)
  (g : alloc.vec.Vec Std.I16) (words : Array Std.U64 68#usize)
  (four : moulin_core.hash.Four) (filled : Array Std.Usize 4#usize)
  (left : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.I16) × (Array Std.U64 68#usize) ×
    moulin_core.hash.Four × (Array Std.Usize 4#usize) × Std.Usize)
    ((alloc.vec.Vec Std.I16) × (Array Std.U64 68#usize)))
  := do
  if left > 0#usize
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut words)
    let (four1, s1) ← moulin_core.hash.Four.words four s
    let words1 := to_slice_mut_back s1
    let s2 ← lift (Array.to_slice words1)
    let i := Slice.len s2
    let i1 ← 2#usize * i
    let (g1, filled1, left1) ←
      matrix.Matrix.read_loop0_loop0_loop0 { start := 0#usize, «end» := i1 } n
        starts g words1 r filled left
    ok (cont (g1, words1, four1, filled1, left1))
  else ok (done (g, words))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::read]: loop 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.read_loop0_loop0
  (n : Std.Usize) (starts : alloc.vec.Vec Std.U16) (g : alloc.vec.Vec Std.I16)
  (words : Array Std.U64 68#usize) (r : Std.Usize)
  (four : moulin_core.hash.Four) (filled : Array Std.Usize 4#usize)
  (left : Std.Usize) :
  Result ((alloc.vec.Vec Std.I16) × (Array Std.U64 68#usize))
  := do
  loop
    (fun (g1, words1, four1, filled1, left1) =>
      matrix.Matrix.read_loop0_loop0.body n starts r g1 words1 four1 filled1
      left1)
    (g, words, four, filled, left)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::read]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.read_loop0.body
  (class1 : class.Class) (seed : Array Std.U8 64#usize) (n : Std.Usize)
  (starts : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec Std.I16) (words : Array Std.U64 68#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I16) × (Array Std.U64 68#usize)) (alloc.vec.Vec Std.I16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some first =>
    let r ← 4#usize * first
    let s ← matrix.stream class1 seed r
    let i ← r + 1#usize
    let s1 ← matrix.stream class1 seed i
    let i1 ← r + 2#usize
    let s2 ← matrix.stream class1 seed i1
    let i2 ← r + 3#usize
    let s3 ← matrix.stream class1 seed i2
    let four ← moulin_core.hash.Four.new (Array.make 4#usize [ s, s1, s2, s3 ])
    let filled := Array.repeat 4#usize 0#usize
    let left ← 4#usize * n
    let (g1, words1) ←
      matrix.Matrix.read_loop0_loop0 n starts g words r four filled left
    ok (cont (iter1, g1, words1))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::read]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.read_loop0
  (iter : core.ops.range.Range Std.Usize) (class1 : class.Class)
  (seed : Array Std.U8 64#usize) (n : Std.Usize)
  (starts : alloc.vec.Vec Std.U16) (g : alloc.vec.Vec Std.I16)
  (words : Array Std.U64 68#usize) :
  Result (alloc.vec.Vec Std.I16)
  := do
  loop
    (fun (iter1, g1, words1) => matrix.Matrix.read_loop0.body class1 seed n
      starts iter1 g1 words1)
    (iter, g, words)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::read]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.Matrix.read
  (class1 : class.Class) (seed : Array Std.U8 64#usize) (n : Std.Usize) :
  Result matrix.Matrix
  := do
  let c ← class.Class.constants class1
  let starts ← matrix.starts
  let i ← core.num.Usize.div_ceil c.rows 4#usize
  let i1 ← i * 4#usize
  let i2 ← i1 * n
  let g ← alloc.vec.from_elem core.clone.CloneI16 0#i16 i2
  let words := Array.repeat 68#usize 0#u64
  let i3 ← core.num.Usize.div_ceil c.rows 4#usize
  let g1 ←
    matrix.Matrix.read_loop0 { start := 0#usize, «end» := i3 } class1 seed n
      starts g words
  let i4 ← c.rows * n
  let g2 ← alloc.vec.Vec.truncate Global g1 i4
  ok { «class» := class1, rows := c.rows, n, g := g2 }

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::row]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.Matrix.row
  (self : matrix.Matrix) (r : Std.Usize) : Result (Slice Std.I16) := do
  let i ← self.n * r
  let i1 ← r + 1#usize
  let i2 ← self.n * i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I16)
    self.g { start := i, «end» := i2 }

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::short]: loop body 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.short_loop0_loop0.body
  (self : matrix.Matrix) (c : class.Class) (rows : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.I16) (bound : Std.I128) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let bound1 ← if i1 = j
                 then ok bound
                 else ok 0#i128
    let s ← matrix.Matrix.row { «class» := c, rows, n := i, g := v } i1
    let s1 ← matrix.Matrix.row { «class» := c, rows, n := i, g := v } j
    let i2 ← matrix.inner s s1
    let i3 ← 20#i128 * i2
    let i4 ← bound1 - i3
    let entry ← i4 <<< matrix.SCALE
    let i5 ← self.rows * i1
    let i6 ← i5 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        a i6
    let a1 := index_mut_back entry
    let i7 ← self.rows * j
    let i8 ← i7 + i1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        a1 i8
    let a2 := index_mut_back1 entry
    ok (cont (iter1, a2))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::short]: loop 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.short_loop0_loop0
  (self : matrix.Matrix) (iter : core.ops.range.Range Std.Usize)
  (c : class.Class) (rows : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.I16) (bound : Std.I128) (a : alloc.vec.Vec Std.I128)
  (i1 : Std.Usize) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, a1) => matrix.Matrix.short_loop0_loop0.body self c rows i v
      bound i1 iter1 a1)
    (iter, a)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::short]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.short_loop0.body
  (self : matrix.Matrix) (c : class.Class) (rows : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.I16) (bound : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i1 =>
    let i2 ← i1 + 1#usize
    let a1 ←
      matrix.Matrix.short_loop0_loop0 self { start := 0#usize, «end» := i2 } c
        rows i v bound a i1
    ok (cont (iter1, a1))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::short]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.short_loop0
  (self : matrix.Matrix) (iter : core.ops.range.Range Std.Usize)
  (c : class.Class) (rows : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.I16) (bound : Std.I128) (a : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, a1) => matrix.Matrix.short_loop0.body self c rows i v bound
      iter1 a1)
    (iter, a)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::short]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.Matrix.short (self : matrix.Matrix) : Result Bool := do
  let c ← class.Class.constants self.class
  let i ← lift (UScalar.hcast .I128 c.slots)
  let i1 ← c.gram * i
  let i2 ← i1 * 128#i128
  let bound ← i2 * 128#i128
  let i3 ← self.rows * self.rows
  let a ← alloc.vec.from_elem core.clone.CloneI128 0#i128 i3
  let a1 ←
    matrix.Matrix.short_loop0 self { start := 0#usize, «end» := self.rows }
      self.class self.rows self.n self.g bound a
  let s := alloc.vec.Vec.deref a1
  let o ← matrix.factor s self.rows
  match o with
  | none => ok false
  | some l =>
    let s1 := alloc.vec.Vec.deref a1
    let s2 := alloc.vec.Vec.deref l
    matrix.dominant s1 s2 self.rows

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::times]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.times_loop0.body
  (v : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (low : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (high : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some c =>
    let i ← Slice.index_usize v c
    let i1 ← 1#i64 <<< 30#i32
    let i2 ← i1 - 1#i64
    let i3 ← lift (i &&& i2)
    let i4 ← lift (IScalar.cast .I32 i3)
    let i5 ← Slice.index_usize v c
    let i6 ← i5 >>> 30#i32
    let i7 ← lift (IScalar.cast .I32 i6)
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) low
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        v1 c
    let (v2, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) high
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        v2 c
    let v3 := index_mut_back1 i7
    let high1 := deref_mut_back1 v3
    let v4 := index_mut_back i4
    let low1 := deref_mut_back v4
    ok (cont (iter1, low1, high1))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::times]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.times_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.I64)
  (low : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (high : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
  := do
  loop
    (fun (iter1, low1, high1) => matrix.Matrix.times_loop0.body v iter1 low1
      high1)
    (iter, low, high)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::times]: loop body 2:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.times_loop1_loop0.body
  (row : Slice Std.I16) (low : Slice Std.I32) (high : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (a : Std.I64) (b : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64 × Std.I64)
    (Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some c =>
    let i ← Slice.index_usize row c
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← Slice.index_usize low c
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_mul i1 i3)
    let a1 ← lift (core.num.I64.wrapping_add a i4)
    let i5 ← Slice.index_usize row c
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← Slice.index_usize high c
    let i8 ← lift (IScalar.cast .I64 i7)
    let i9 ← lift (core.num.I64.wrapping_mul i6 i8)
    let b1 ← lift (core.num.I64.wrapping_add b i9)
    ok (cont (iter1, a1, b1))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::times]: loop 2:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.times_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.I16)
  (low : Slice Std.I32) (high : Slice Std.I32) (a : Std.I64) (b : Std.I64) :
  Result (Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, a1, b1) => matrix.Matrix.times_loop1_loop0.body row low high
      iter1 a1 b1)
    (iter, a, b)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::times]: loop body 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.times_loop1.body
  (c : class.Class) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.I16)
  (low : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (high : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let row ← matrix.Matrix.row { «class» := c, rows := i, n := i1, g := v } r
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) low
    let low1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.I32) v1 { «end» := i1 }
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) high
    let high1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.I32) v2 { «end» := i1 }
    let i2 := Slice.len row
    let (a, b) ←
      matrix.Matrix.times_loop1_loop0 { start := 0#usize, «end» := i2 } row
        low1 high1 0#i64 0#i64
    let i3 ← lift (IScalar.cast .I128 a)
    let i4 ← lift (IScalar.cast .I128 b)
    let i5 ← i4 <<< 30#i32
    let i6 ← lift (core.num.I128.wrapping_add i3 i5)
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        v3 r
    let v4 := index_mut_back i6
    let out1 := deref_mut_back v4
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::times]: loop 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.times_loop1
  (iter : core.ops.range.Range Std.Usize) (c : class.Class) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.I16)
  (low : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (high : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, out1) => matrix.Matrix.times_loop1.body c i i1 v low high
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::times]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.Matrix.times
  (self : matrix.Matrix) (v : Slice Std.I64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  let v1 ← alloc.vec.from_elem core.clone.CloneI32 0#i32 self.n
  let low ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ← alloc.vec.from_elem core.clone.CloneI32 0#i32 self.n
  let high ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) v2
  let (low1, high1) ←
    matrix.Matrix.times_loop0 { start := 0#usize, «end» := self.n } v low high
  let v3 ← alloc.vec.from_elem core.clone.CloneI128 0#i128 self.rows
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) v3
  matrix.Matrix.times_loop1 { start := 0#usize, «end» := self.rows } 
    self.class self.rows self.n self.g low1 high1 out

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop body 2:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop0_loop0_loop0.body
  (row : Slice Std.I16) (piece : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (part : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some c =>
    let i ← Slice.index_usize part c
    let i1 ← Slice.index_usize row c
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (IScalar.cast .I64 piece)
    let i4 ← lift (core.num.I64.wrapping_mul i2 i3)
    let i5 ← lift (core.num.I64.wrapping_add i i4)
    let s ← Slice.update part c i5
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop 2:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.I16)
  (piece : Std.I32) (part : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, part1) => matrix.Matrix.back_loop0_loop0_loop0.body row piece
      iter1 part1)
    (iter, part)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop body 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop0_loop0.body
  (i : Std.Usize) (chi : Slice glaze_lasting.zq.Zq) (r : Std.Usize)
  (row : Slice Std.I16) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some p =>
    let z ← Slice.index_usize chi r
    let i1 ← glaze_lasting.zq.Zq.value z
    let i2 ← lift (UScalar.cast .U32 p)
    let i3 ← 22#u32 * i2
    let i4 ← moulin_mpc.ring.int192.I192.shr i1 i3
    let i5 ← Array.index_usize i4 0#usize
    let i6 ← lift (i5 &&& 4194303#u64)
    let piece ← lift (UScalar.hcast .I32 i6)
    let i7 ← i * p
    let i8 ← p + 1#usize
    let i9 ← i * i8
    let (part, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) sums { start := i7, «end» := i9 }
    let i10 := Slice.len row
    let part1 ←
      matrix.Matrix.back_loop0_loop0_loop0 { start := 0#usize, «end» := i10 }
        row piece part
    let sums1 := index_mut_back part1
    ok (cont (iter1, sums1))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop 1:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (chi : Slice glaze_lasting.zq.Zq) (sums : alloc.vec.Vec Std.I64)
  (r : Std.Usize) (row : Slice Std.I16) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, sums1) => matrix.Matrix.back_loop0_loop0.body i chi r row
      iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop body 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop0.body
  (c : class.Class) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.I16) (chi : Slice glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some r =>
    let row ← matrix.Matrix.row { «class» := c, rows := i, n := i1, g := v } r
    let sums1 ←
      matrix.Matrix.back_loop0_loop0 { start := 0#usize, «end» := 6#usize } i1
        chi sums r row
    ok (cont (iter1, sums1))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop 0:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop0
  (iter : core.ops.range.Range Std.Usize) (c : class.Class) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.I16)
  (chi : Slice glaze_lasting.zq.Zq) (sums : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, sums1) => matrix.Matrix.back_loop0.body c i i1 v chi iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop body 4:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop1_loop0.body
  (i : Std.Usize) (sums : alloc.vec.Vec Std.I64) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (whole : moulin_mpc.ring.int192.I192)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.ring.int192.I192) moulin_mpc.ring.int192.I192)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done whole)
  | some p =>
    let i1 ← i * p
    let i2 ← i1 + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) sums
        i2
    let i4 ← moulin_mpc.ring.int192.I192.from_i64 i3
    let i5 ← lift (UScalar.cast .U32 p)
    let i6 ← 22#u32 * i5
    let i7 ← moulin_mpc.ring.int192.I192.shl i4 i6
    let whole1 ← moulin_mpc.ring.int192.I192.add whole i7
    ok (cont (iter1, whole1))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop 4:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (sums : alloc.vec.Vec Std.I64) (c : Std.Usize)
  (whole : moulin_mpc.ring.int192.I192) :
  Result moulin_mpc.ring.int192.I192
  := do
  loop
    (fun (iter1, whole1) => matrix.Matrix.back_loop1_loop0.body i sums c iter1
      whole1)
    (iter, whole)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop body 3:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop1.body
  (i : Std.Usize) (sums : alloc.vec.Vec Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let whole ←
      matrix.Matrix.back_loop1_loop0 { start := 0#usize, «end» := 6#usize } i
        sums c moulin_mpc.ring.int192.I192.ZERO
    let z ← glaze_lasting.zq.Zq.from_big whole
    let out1 ← alloc.vec.Vec.push out z
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]: loop 3:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.matrix.Matrix.back_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (sums : alloc.vec.Vec Std.I64) (out : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, out1) => matrix.Matrix.back_loop1.body i sums iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::matrix::{glaze_lasting_levers::matrix::Matrix}::back]:
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
def _root_.glaze_lasting_levers.matrix.Matrix.back
  (self : matrix.Matrix) (chi : Slice glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  let i ← 6#usize * self.n
  let sums ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let sums1 ←
    matrix.Matrix.back_loop0 { start := 0#usize, «end» := self.rows }
      self.class self.rows self.n self.g chi sums
  let out := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq self.n
  matrix.Matrix.back_loop1 { start := 0#usize, «end» := self.n } self.n sums1
    out

end glaze_lasting_levers
