-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.Suite
import Rust.Nilas.Funs.Vector
import Rust.Nilas.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::commit::digest_from]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.digest_from
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + 64#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [nilas::commit::opening_from]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.opening_from
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 48#usize)
  := do
  let out := Array.repeat 48#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + 48#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [nilas::commit::salt_from]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.salt_from
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + 32#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [nilas::commit::digest_at]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.digest_at
  (bytes : Slice Std.U8) («at» : Std.Usize) (digest : Array Std.U8 64#usize) :
  Result Bool
  := do
  let a ← commit.digest_from bytes «at»
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a digest

/-- [nilas::commit::stem]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.stem
  (scope : Array Std.U8 64#usize) (party1 : Std.U8) (opening : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len opening
  let i1 ← 65#usize + i
  let input := alloc.vec.Vec.with_capacity Std.U8 i1
  let s ← lift (Array.to_slice scope)
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
  let input2 ← alloc.vec.Vec.push input1 party1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input2 opening

/-- [nilas::commit::pad_mod_q]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.pad_mod_q
  (label : Slice Std.U8) (scope : Array Std.U8 64#usize) (party1 : Std.U8)
  (opening : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let input ← commit.stem scope party1 opening
  let s := alloc.vec.Vec.deref input
  let out ← hash.g_mod_q label s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [nilas::commit::pad_bits]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.pad_bits
  (label : Slice Std.U8) (scope : Array Std.U8 64#usize) (party1 : Std.U8)
  (opening : Slice Std.U8) (bits : Std.U32) :
  Result ((Array Std.U8 64#usize) × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let input ← commit.stem scope party1 opening
  let s := alloc.vec.Vec.deref input
  let i ← vector.packed_len suite.K bits
  let i1 ← 64#usize + i
  let bytes ← hash.g label s i1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  let s1 := alloc.vec.Vec.deref bytes
  let a ← commit.digest_from s1 0#usize
  let s2 := alloc.vec.Vec.deref bytes
  let a1 ← vector.get_vector s2 64#usize bits
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes
  ok (a, a1)

/-- [nilas::commit::exponents]: loop body 0:
    Source: 'nilas/src/commit.rs' -/
@[rust_loop_body]
def _root_.nilas.commit.exponents_loop.body
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 2#usize * j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes
        i
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ← 2#usize * j
    let i4 ← i3 + 1#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes
        i4
    let i6 ← lift (UScalar.cast .U16 i5)
    let i7 ← 256#u16 * i6
    let i8 ← i2 + i7
    let i9 ← i8 % 512#u16
    let out1 ← alloc.vec.Vec.push out i9
    ok (cont (iter1, out1))

/-- [nilas::commit::exponents]: loop 0:
    Source: 'nilas/src/commit.rs' -/
@[rust_loop]
def _root_.nilas.commit.exponents_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => commit.exponents_loop.body bytes iter1 out1)
    (iter, out)

/-- [nilas::commit::exponents]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.exponents
  (label : Slice Std.U8) (input : Slice Std.U8) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← 2#usize * n
  let bytes ← hash.g label input i
  commit.exponents_loop { start := 0#usize, «end» := n } bytes
    (alloc.vec.Vec.new Std.U16)

/-- [nilas::commit::key_id]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.key_id
  (label : Slice Std.U8) (list1 : Array Std.U8 64#usize)
  (signers : Slice Std.U8) (digests : Slice Std.U8)
  (salt : Array Std.U8 32#usize) (terms : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice list1)
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i := Slice.len signers
  let i1 ← lift (UScalar.cast .U8 i)
  let input1 ← alloc.vec.Vec.push input i1
  let input2 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 signers
  let input3 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input2 digests
  let s1 ← lift (Array.to_slice salt)
  let input4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input3 s1
  let input5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input4 terms
  let s2 := alloc.vec.Vec.deref input5
  let v ← hash.g label s2 64#usize
  let s3 := alloc.vec.Vec.deref v
  commit.digest_from s3 0#usize

/-- [nilas::commit::turns]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.turns
  (label : Slice Std.U8) (kid : Array Std.U8 64#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let s ← lift (Array.to_slice kid)
  commit.exponents label s n

/-- [nilas::commit::spins]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.spins
  (label : Slice Std.U8) (kid : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize)
  (digests : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let s ← lift (Array.to_slice kid)
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice mu)
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s1
  let s2 ← lift (Array.to_slice salt)
  let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s2
  let input3 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input2 digests
  let s3 := alloc.vec.Vec.deref input3
  let i := Slice.len digests
  let i1 ← i / 64#usize
  commit.exponents label s3 i1

/-- [nilas::commit::open_sum]: loop body 0:
    Source: 'nilas/src/commit.rs' -/
@[rust_loop_body]
def _root_.nilas.commit.open_sum_loop.body
  (label : Slice Std.U8) (scope : Array Std.U8 64#usize)
  (signers : Slice Std.U8) (digests : Slice Std.U8) (openings : Slice Std.U8)
  (rotations : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize) × Bool) ((Array (Array Std.U32 256#usize) 6#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let i ← Slice.index_usize signers j
    let i1 ← 48#usize * j
    let i2 ← 48#usize * j
    let i3 ← i2 + 48#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) openings { start := i1, «end» := i3 }
    let (digest, pad) ← commit.pad_mod_q label scope i s
    let good1 : Bool ←
      if good
      then do
           let i4 ← 64#usize * j
           commit.digest_at digests i4 digest
      else ok false
    let i4 ← Slice.index_usize rotations j
    let i5 ← vector.negated i4
    let out1 ← vector.add_rotated out pad i5
    ok (cont (iter1, out1, good1))

/-- [nilas::commit::open_sum]: loop 0:
    Source: 'nilas/src/commit.rs' -/
@[rust_loop]
def _root_.nilas.commit.open_sum_loop
  (iter : core.ops.range.Range Std.Usize) (label : Slice Std.U8)
  (scope : Array Std.U8 64#usize) (signers : Slice Std.U8)
  (digests : Slice Std.U8) (openings : Slice Std.U8)
  (rotations : Slice Std.U16) (out : Array (Array Std.U32 256#usize) 6#usize)
  (good : Bool) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => commit.open_sum_loop.body label scope signers
      digests openings rotations iter1 out1 good1)
    (iter, out, good)

/-- [nilas::commit::open_sum]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.open_sum
  (label : Slice Std.U8) (scope : Array Std.U8 64#usize)
  (signers : Slice Std.U8) (digests : Slice Std.U8) (openings : Slice Std.U8)
  (rotations : Slice Std.U16) (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Option (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let i := Slice.len signers
  let (out, good) ←
    commit.open_sum_loop { start := 0#usize, «end» := i } label scope signers
      digests openings rotations sum true
  if good
  then ok (some out)
  else ok none

/-- [nilas::commit::open_sum_bits]: loop body 0:
    Source: 'nilas/src/commit.rs' -/
@[rust_loop_body]
def _root_.nilas.commit.open_sum_bits_loop.body
  (label : Slice Std.U8) (scope : Array Std.U8 64#usize)
  (signers : Slice Std.U8) (digests : Slice Std.U8) (openings : Slice Std.U8)
  (rotations : Slice Std.U16) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize) × Bool) ((Array (Array Std.U32 256#usize) 6#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let i ← Slice.index_usize signers j
    let i1 ← 48#usize * j
    let i2 ← 48#usize * j
    let i3 ← i2 + 48#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) openings { start := i1, «end» := i3 }
    let (digest, pad) ← commit.pad_bits label scope i s bits
    let good1 : Bool ←
      if good
      then do
           let i4 ← 64#usize * j
           commit.digest_at digests i4 digest
      else ok false
    let i4 ← Slice.index_usize rotations j
    let i5 ← vector.negated i4
    let out1 ← vector.add_rotated_bits out pad i5 bits
    ok (cont (iter1, out1, good1))

/-- [nilas::commit::open_sum_bits]: loop 0:
    Source: 'nilas/src/commit.rs' -/
@[rust_loop]
def _root_.nilas.commit.open_sum_bits_loop
  (iter : core.ops.range.Range Std.Usize) (label : Slice Std.U8)
  (scope : Array Std.U8 64#usize) (signers : Slice Std.U8)
  (digests : Slice Std.U8) (openings : Slice Std.U8)
  (rotations : Slice Std.U16) (bits : Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) (good : Bool) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => commit.open_sum_bits_loop.body label scope
      signers digests openings rotations bits iter1 out1 good1)
    (iter, out, good)

/-- [nilas::commit::open_sum_bits]:
    Source: 'nilas/src/commit.rs' -/
def _root_.nilas.commit.open_sum_bits
  (label : Slice Std.U8) (scope : Array Std.U8 64#usize)
  (signers : Slice Std.U8) (digests : Slice Std.U8) (openings : Slice Std.U8)
  (rotations : Slice Std.U16) (sum : Array (Array Std.U32 256#usize) 6#usize)
  (bits : Std.U32) :
  Result (Option (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let i := Slice.len signers
  let (out, good) ←
    commit.open_sum_bits_loop { start := 0#usize, «end» := i } label scope
      signers digests openings rotations bits sum true
  if good
  then ok (some out)
  else ok none

end nilas
