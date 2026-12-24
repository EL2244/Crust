-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.Suite
import Rust.Nilas.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::vector::rotate]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.rotate_loop0.body
  (p : Array Std.U32 256#usize) (g : Std.U16) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      if g >= 256#u16
      then do
           let i1 ← 256#usize + j
           let i2 ← i1 - e
           Array.index_usize p i2
      else
        do
        let i1 ← 256#usize + j
        let i2 ← i1 - e
        let i3 ← Array.index_usize p i2
        mldsa.ring.sub 0#u32 i3
    let a ← Array.update out j i
    ok (cont (iter1, a))

/-- [nilas::vector::rotate]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.rotate_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (g : Std.U16) (e : Std.Usize) (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => vector.rotate_loop0.body p g e iter1 out1)
    (iter, out)

/-- [nilas::vector::rotate]: loop body 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.rotate_loop1.body
  (p : Array Std.U32 256#usize) (g : Std.U16) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      if g >= 256#u16
      then
        do
        let i1 ← j - e
        let i2 ← Array.index_usize p i1
        mldsa.ring.sub 0#u32 i2
      else do
           let i1 ← j - e
           Array.index_usize p i1
    let a ← Array.update out j i
    ok (cont (iter1, a))

/-- [nilas::vector::rotate]: loop 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.rotate_loop1
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (g : Std.U16) (e : Std.Usize) (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => vector.rotate_loop1.body p g e iter1 out1)
    (iter, out)

/-- [nilas::vector::rotate]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.rotate
  (p : Array Std.U32 256#usize) (g : Std.U16) :
  Result (Array Std.U32 256#usize)
  := do
  let i ← lift (UScalar.cast .Usize g)
  let e ← i % 256#usize
  let out := Array.repeat 256#usize 0#u32
  let out1 ← vector.rotate_loop0 { start := 0#usize, «end» := e } p g e out
  vector.rotate_loop1 { start := e, «end» := 256#usize } p g e out1

/-- [nilas::vector::packed_len]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.packed_len (n : Std.Usize) (bits : Std.U32) : Result Std.Usize := do
  let i ← 32#usize * n
  let i1 ← lift (UScalar.cast .Usize bits)
  i * i1

/-- [nilas::vector::put_polys]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.put_polys_loop.body
  (v : Slice (Array Std.U32 256#usize)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (row : Array Std.U8 736#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 736#usize)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize v i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut row)
    let s1 ← mldsa.encode.pack a bits s 0#usize
    let row1 := to_slice_mut_back s1
    let i1 ← vector.packed_len 1#usize bits
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) row1
        { «end» := i1 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    ok (cont (iter1, out1, row1))

/-- [nilas::vector::put_polys]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.put_polys_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (v : Slice (Array Std.U32 256#usize)) (bits : Std.U32)
  (row : Array Std.U8 736#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, row1) => vector.put_polys_loop.body v bits iter1 out1
      row1)
    (iter, out, row)

/-- [nilas::vector::put_polys]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.put_polys
  (out : alloc.vec.Vec Std.U8) (v : Slice (Array Std.U32 256#usize))
  (n : Std.Usize) (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let row := Array.repeat 736#usize 0#u8
  vector.put_polys_loop { start := 0#usize, «end» := n } out v bits row

/-- [nilas::vector::get_polys]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.get_polys_loop.body
  (bytes : Slice Std.U8) («from» : Std.Usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← vector.packed_len i bits
    let i2 ← «from» + i1
    let a ← mldsa.encode.unpack bytes i2 bits
    let s ← Slice.update v i a
    ok (cont (iter1, s))

/-- [nilas::vector::get_polys]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.get_polys_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («from» : Std.Usize) (bits : Std.U32) (v : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => vector.get_polys_loop.body bytes «from» bits iter1 v1)
    (iter, v)

/-- [nilas::vector::get_polys]:
    Source: 'nilas/src/vector.rs' -/
@[reducible]
def _root_.nilas.vector.get_polys
  (bytes : Slice Std.U8) («from» : Std.Usize) (bits : Std.U32)
  (v : Slice (Array Std.U32 256#usize)) (n : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  vector.get_polys_loop { start := 0#usize, «end» := n } bytes «from» bits v

/-- [nilas::vector::get_vector]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.get_vector
  (bytes : Slice Std.U8) («from» : Std.Usize) (bits : Std.U32) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let v := Array.repeat 6#usize a
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut v)
  let s1 ← vector.get_polys bytes «from» bits s suite.K
  ok (to_slice_mut_back s1)

/-- [nilas::vector::add_rotated]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.add_rotated_loop.body
  (v : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize sum i
    let a1 ← Array.index_usize v i
    let a2 ← vector.rotate a1 g
    let a3 ← mldsa.ring.add_assign a a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [nilas::vector::add_rotated]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.add_rotated_loop
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize)
  (v : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, sum1) => vector.add_rotated_loop.body v g iter1 sum1)
    (iter, sum)

/-- [nilas::vector::add_rotated]:
    Source: 'nilas/src/vector.rs' -/
@[reducible]
def _root_.nilas.vector.add_rotated
  (sum : Array (Array Std.U32 256#usize) 6#usize)
  (v : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  vector.add_rotated_loop { start := 0#usize, «end» := suite.K } sum v g

/-- [nilas::vector::negated]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.negated (g : Std.U16) : Result Std.U16 := do
  let i ← g + 256#u16
  i % 512#u16

/-- [nilas::vector::add_bits]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.add_bits_loop.body
  (p : Array Std.U32 256#usize) (mask : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← Array.index_usize p j
    let i2 ← lift (core.num.U32.wrapping_add i i1)
    let i3 ← lift (i2 &&& mask)
    let a ← Array.update sum j i3
    ok (cont (iter1, a))

/-- [nilas::vector::add_bits]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.add_bits_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 256#usize)
  (p : Array Std.U32 256#usize) (mask : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => vector.add_bits_loop.body p mask iter1 sum1)
    (iter, sum)

/-- [nilas::vector::add_bits]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.add_bits
  (sum : Array Std.U32 256#usize) (p : Array Std.U32 256#usize)
  (bits : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  let i ← 1#u32 <<< bits
  let mask ← i - 1#u32
  vector.add_bits_loop { start := 0#usize, «end» := 256#usize } sum p mask

/-- [nilas::vector::rotate_bits]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.rotate_bits_loop0.body
  (p : Array Std.U32 256#usize) (g : Std.U16) (e : Std.Usize) (mask : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      if g >= 256#u16
      then do
           let i1 ← 256#usize + j
           let i2 ← i1 - e
           Array.index_usize p i2
      else
        do
        let i1 ← 256#usize + j
        let i2 ← i1 - e
        let i3 ← Array.index_usize p i2
        let i4 ← lift (core.num.U32.wrapping_sub 0#u32 i3)
        ok (i4 &&& mask)
    let a ← Array.update out j i
    ok (cont (iter1, a))

/-- [nilas::vector::rotate_bits]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.rotate_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (g : Std.U16) (e : Std.Usize) (mask : Std.U32)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => vector.rotate_bits_loop0.body p g e mask iter1 out1)
    (iter, out)

/-- [nilas::vector::rotate_bits]: loop body 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.rotate_bits_loop1.body
  (p : Array Std.U32 256#usize) (g : Std.U16) (e : Std.Usize) (mask : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      if g >= 256#u16
      then
        do
        let i1 ← j - e
        let i2 ← Array.index_usize p i1
        let i3 ← lift (core.num.U32.wrapping_sub 0#u32 i2)
        ok (i3 &&& mask)
      else do
           let i1 ← j - e
           Array.index_usize p i1
    let a ← Array.update out j i
    ok (cont (iter1, a))

/-- [nilas::vector::rotate_bits]: loop 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.rotate_bits_loop1
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (g : Std.U16) (e : Std.Usize) (mask : Std.U32)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => vector.rotate_bits_loop1.body p g e mask iter1 out1)
    (iter, out)

/-- [nilas::vector::rotate_bits]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.rotate_bits
  (p : Array Std.U32 256#usize) (g : Std.U16) (bits : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  let i ← lift (UScalar.cast .Usize g)
  let e ← i % 256#usize
  let i1 ← 1#u32 <<< bits
  let mask ← i1 - 1#u32
  let out := Array.repeat 256#usize 0#u32
  let out1 ←
    vector.rotate_bits_loop0 { start := 0#usize, «end» := e } p g e mask out
  vector.rotate_bits_loop1 { start := e, «end» := 256#usize } p g e mask out1

/-- [nilas::vector::add_rotated_bits]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.add_rotated_bits_loop.body
  (v : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize sum i
    let a1 ← Array.index_usize v i
    let a2 ← vector.rotate_bits a1 g bits
    let a3 ← vector.add_bits a a2 bits
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [nilas::vector::add_rotated_bits]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.add_rotated_bits_loop
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize)
  (v : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16) (bits : Std.U32)
  :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, sum1) => vector.add_rotated_bits_loop.body v g bits iter1
      sum1)
    (iter, sum)

/-- [nilas::vector::add_rotated_bits]:
    Source: 'nilas/src/vector.rs' -/
@[reducible]
def _root_.nilas.vector.add_rotated_bits
  (sum : Array (Array Std.U32 256#usize) 6#usize)
  (v : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16) (bits : Std.U32)
  :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  vector.add_rotated_bits_loop { start := 0#usize, «end» := suite.K } sum v g
    bits

/-- [nilas::vector::poly_below_q]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.poly_below_q_loop.body
  (p : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i ← Array.index_usize p j
    if i >= mldsa.ring.Q
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [nilas::vector::poly_below_q]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.poly_below_q_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => vector.poly_below_q_loop.body p iter1 good1)
    (iter, good)

/-- [nilas::vector::poly_below_q]:
    Source: 'nilas/src/vector.rs' -/
@[reducible]
def _root_.nilas.vector.poly_below_q (p : Array Std.U32 256#usize) : Result Bool := do
  vector.poly_below_q_loop { start := 0#usize, «end» := 256#usize } p true

/-- [nilas::vector::below_q]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.below_q_loop.body
  (v : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let a ← Slice.index_usize v i
    let b ← vector.poly_below_q a
    if b
    then ok (cont (iter1, good))
    else ok (cont (iter1, false))

/-- [nilas::vector::below_q]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.below_q_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => vector.below_q_loop.body v iter1 good1)
    (iter, good)

/-- [nilas::vector::below_q]:
    Source: 'nilas/src/vector.rs' -/
@[reducible]
def _root_.nilas.vector.below_q
  (v : Slice (Array Std.U32 256#usize)) (n : Std.Usize) : Result Bool := do
  vector.below_q_loop { start := 0#usize, «end» := n } v true

/-- [nilas::vector::Q_BITS]
    Source: 'nilas/src/vector.rs' -/
@[global_simps, irreducible] def _root_.nilas.vector.Q_BITS : Std.U32 := 23#u32

/-- [nilas::vector::dec]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.dec (x : Std.U32) (bits : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i1 ← 2#u64 * i
  let i2 ← lift (UScalar.cast .U64 x)
  let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
  let i4 ← 1#u64 <<< bits
  let i5 ← lift (core.num.U64.wrapping_add i3 i4)
  let i6 ← bits + 1#u32
  let i7 ← i5 >>> i6
  ok (UScalar.cast .U32 i7)

/-- [nilas::vector::dec_vector]: loop body 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.dec_vector_loop0_loop0.body
  (x : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Array.index_usize x i
    let i1 ← Array.index_usize a j
    let i2 ← vector.dec i1 bits
    let (a1, index_mut_back) ← Array.index_mut_usize out i
    let a2 ← Array.update a1 j i2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [nilas::vector::dec_vector]: loop 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.dec_vector_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => vector.dec_vector_loop0_loop0.body x bits i iter1
      out1)
    (iter, out)

/-- [nilas::vector::dec_vector]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.dec_vector_loop0.body
  (x : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      vector.dec_vector_loop0_loop0 { start := 0#usize, «end» := 256#usize } x
        bits out i
    ok (cont (iter1, out1))

/-- [nilas::vector::dec_vector]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.dec_vector_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => vector.dec_vector_loop0.body x bits iter1 out1)
    (iter, out)

/-- [nilas::vector::dec_vector]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.dec_vector
  (x : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat 6#usize a
  vector.dec_vector_loop0 { start := 0#usize, «end» := suite.K } x bits out

/-- [nilas::vector::recentre]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.recentre_loop.body
  (p : Array Std.U32 256#usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let i ← Array.index_usize p j
    let i1 ← lift (UScalar.hcast .I32 i)
    let i2 ← bits - 1#u32
    let i3 ← 1#i32 <<< i2
    let i4 ← i1 - i3
    let a ← Array.update z j i4
    ok (cont (iter1, a))

/-- [nilas::vector::recentre]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.recentre_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (bits : Std.U32) (z : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, z1) => vector.recentre_loop.body p bits iter1 z1)
    (iter, z)

/-- [nilas::vector::recentre]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.recentre
  (p : Array Std.U32 256#usize) (bits : Std.U32) :
  Result (Array Std.I32 256#usize)
  := do
  let z := Array.repeat 256#usize 0#i32
  vector.recentre_loop { start := 0#usize, «end» := 256#usize } p bits z

/-- [nilas::vector::get_response]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.get_response_loop.body
  (bytes : Slice Std.U8) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.I32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I32
    256#usize) 5#usize)) (Array (Array Std.I32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← vector.packed_len i bits
    let a ← mldsa.encode.unpack bytes i1 bits
    let a1 ← vector.recentre a bits
    let a2 ← Array.update z i a1
    ok (cont (iter1, a2))

/-- [nilas::vector::get_response]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.get_response_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (bits : Std.U32) (z : Array (Array Std.I32 256#usize) 5#usize) :
  Result (Array (Array Std.I32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, z1) => vector.get_response_loop.body bytes bits iter1 z1)
    (iter, z)

/-- [nilas::vector::get_response]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.get_response
  (bytes : Slice Std.U8) (bits : Std.U32) :
  Result (Array (Array Std.I32 256#usize) 5#usize)
  := do
  let a := Array.repeat 256#usize 0#i32
  let z := Array.repeat 5#usize a
  vector.get_response_loop { start := 0#usize, «end» := suite.L } bytes bits z

/-- [nilas::vector::image]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.image_loop0.body
  (x1 : Array (Array Std.I32 256#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ← Array.index_usize x1 i
    let a1 ← mldsa.ring.lifted a
    let a2 ← Array.update v i a1
    ok (cont (iter1, a2))

/-- [nilas::vector::image]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.image_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x1 : Array (Array Std.I32 256#usize) 5#usize)
  (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, v1) => vector.image_loop0.body x1 iter1 v1)
    (iter, v)

/-- [nilas::vector::image]: loop body 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.image_loop1.body
  (x2 : Array (Array Std.I32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize x2 i
    let e ← mldsa.ring.lifted a
    let (a1, index_mut_back) ← Array.index_mut_usize out i
    let a2 ← mldsa.ring.add_assign a1 e
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) e
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [nilas::vector::image]: loop 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.image_loop1
  (iter : core.ops.range.Range Std.Usize)
  (x2 : Array (Array Std.I32 256#usize) 6#usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => vector.image_loop1.body x2 iter1 out1)
    (iter, out)

/-- [nilas::vector::image]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.image
  (a : mldsa.ring.Matrix) (x1 : Array (Array Std.I32 256#usize) 5#usize)
  (x2 : Array (Array Std.I32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let v := Array.repeat 5#usize a1
  let v1 ← vector.image_loop0 { start := 0#usize, «end» := suite.L } x1 v
  let a2 := Array.repeat 256#usize 0#u32
  let out := Array.repeat 6#usize a2
  let s ← lift (Array.to_slice v1)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s2 ← mldsa.ring.Matrix.times a s s1
  let out1 := to_slice_mut_back s2
  let out2 ← vector.image_loop1 { start := 0#usize, «end» := suite.K } x2 out1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  ok out2

/-- [nilas::vector::rotate_short]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.rotate_short_loop0.body
  (p : Array Std.I32 256#usize) (e : Std.Usize) (sign : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 256#usize + j
    let i1 ← i - e
    let i2 ← Array.index_usize p i1
    let i3 ← -. sign
    let i4 ← lift (core.num.I32.wrapping_mul i2 i3)
    let a ← Array.update out j i4
    ok (cont (iter1, a))

/-- [nilas::vector::rotate_short]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.rotate_short_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (e : Std.Usize) (sign : Std.I32) (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, out1) => vector.rotate_short_loop0.body p e sign iter1 out1)
    (iter, out)

/-- [nilas::vector::rotate_short]: loop body 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.rotate_short_loop1.body
  (p : Array Std.I32 256#usize) (e : Std.Usize) (sign : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j - e
    let i1 ← Array.index_usize p i
    let i2 ← lift (core.num.I32.wrapping_mul i1 sign)
    let a ← Array.update out j i2
    ok (cont (iter1, a))

/-- [nilas::vector::rotate_short]: loop 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.rotate_short_loop1
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (e : Std.Usize) (sign : Std.I32) (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, out1) => vector.rotate_short_loop1.body p e sign iter1 out1)
    (iter, out)

/-- [nilas::vector::rotate_short]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.rotate_short
  (p : Array Std.I32 256#usize) (g : Std.U16) :
  Result (Array Std.I32 256#usize)
  := do
  let i ← lift (UScalar.cast .Usize g)
  let e ← i % 256#usize
  let sign ← if g >= 256#u16
             then ok (-1)#i32
             else ok 1#i32
  let out := Array.repeat 256#usize 0#i32
  let out1 ←
    vector.rotate_short_loop0 { start := 0#usize, «end» := e } p e sign out
  vector.rotate_short_loop1 { start := e, «end» := 256#usize } p e sign out1

/-- [nilas::vector::enc]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.enc (x : Std.U32) (bits : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← i <<< bits
  let n ← lift (core.num.U64.wrapping_add i1 4190208#u64)
  let i2 ← n >>> 22#i32
  let i3 ← lift (core.num.U64.wrapping_mul i2 8396807#u64)
  let t ← i3 >>> 24#i32
  let i4 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i5 ← lift (core.num.U64.wrapping_mul t i4)
  let i6 ← lift (core.num.U64.wrapping_sub n i5)
  let rest ← lift (UScalar.cast .U32 i6)
  let i7 ← lift (core.num.U32.wrapping_sub rest mldsa.ring.Q)
  let i8 ← i7 >>> 31#i32
  let short ← lift (1#u32 ^^^ i8)
  let i9 ← lift (UScalar.cast .U32 t)
  let i10 ← lift (core.num.U32.wrapping_add i9 short)
  let i11 ← 1#u32 <<< bits
  let i12 ← i11 - 1#u32
  ok (i10 &&& i12)

/-- [nilas::vector::enc_vector]: loop body 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.enc_vector_loop0_loop0.body
  (w : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Array.index_usize w i
    let i1 ← Array.index_usize a j
    let i2 ← vector.enc i1 bits
    let (a1, index_mut_back) ← Array.index_mut_usize out i
    let a2 ← Array.update a1 j i2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [nilas::vector::enc_vector]: loop 1:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.enc_vector_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => vector.enc_vector_loop0_loop0.body w bits i iter1
      out1)
    (iter, out)

/-- [nilas::vector::enc_vector]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.enc_vector_loop0.body
  (w : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      vector.enc_vector_loop0_loop0 { start := 0#usize, «end» := 256#usize } w
        bits out i
    ok (cont (iter1, out1))

/-- [nilas::vector::enc_vector]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.enc_vector_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => vector.enc_vector_loop0.body w bits iter1 out1)
    (iter, out)

/-- [nilas::vector::enc_vector]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.enc_vector
  (w : Array (Array Std.U32 256#usize) 6#usize) (bits : Std.U32) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat 6#usize a
  vector.enc_vector_loop0 { start := 0#usize, «end» := suite.K } w bits out

/-- [nilas::vector::offset]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.offset_loop.body
  (z : Array Std.I32 256#usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some j =>
    let i ← Array.index_usize z j
    let i1 ← lift (IScalar.hcast .U32 i)
    let i2 ← bits - 1#u32
    let i3 ← 1#u32 <<< i2
    let i4 ← lift (core.num.U32.wrapping_add i1 i3)
    let i5 ← 1#u32 <<< bits
    let i6 ← i5 - 1#u32
    let i7 ← lift (i4 &&& i6)
    let a ← Array.update p j i7
    ok (cont (iter1, a))

/-- [nilas::vector::offset]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.offset_loop
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.I32 256#usize)
  (bits : Std.U32) (p : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, p1) => vector.offset_loop.body z bits iter1 p1)
    (iter, p)

/-- [nilas::vector::offset]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.offset
  (z : Array Std.I32 256#usize) (bits : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  let p := Array.repeat 256#usize 0#u32
  vector.offset_loop { start := 0#usize, «end» := 256#usize } z bits p

/-- [nilas::vector::put_response]: loop body 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop_body]
def _root_.nilas.vector.put_response_loop.body
  (z : Array (Array Std.I32 256#usize) 5#usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (row : Array Std.U8 736#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 736#usize)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize z i
    let a1 ← vector.offset a bits
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut row)
    let s1 ← mldsa.encode.pack a1 bits s 0#usize
    let row1 := to_slice_mut_back s1
    let i1 ← vector.packed_len 1#usize bits
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) row1
        { «end» := i1 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    ok (cont (iter1, out1, row1))

/-- [nilas::vector::put_response]: loop 0:
    Source: 'nilas/src/vector.rs' -/
@[rust_loop]
def _root_.nilas.vector.put_response_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (z : Array (Array Std.I32 256#usize) 5#usize) (bits : Std.U32)
  (row : Array Std.U8 736#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, row1) => vector.put_response_loop.body z bits iter1 out1
      row1)
    (iter, out, row)

/-- [nilas::vector::put_response]:
    Source: 'nilas/src/vector.rs' -/
def _root_.nilas.vector.put_response
  (out : alloc.vec.Vec Std.U8) (z : Array (Array Std.I32 256#usize) 5#usize)
  (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let row := Array.repeat 736#usize 0#u8
  vector.put_response_loop { start := 0#usize, «end» := suite.L } out z bits
    row

end nilas
