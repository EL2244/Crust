-- Written by code/translate.sh from the crate varve-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.VarveKeysHash.Types
import Rust.VarveKeysHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_keys_hash

variable [X : Ext]

/-- [varve::hash::start]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_keys_hash.varve.hash.start
  (label : Slice Std.U8) (first : Slice Std.U8) : Result mldsa.keccak.Xof := do
  let x ← mldsa.keccak.Xof.labelled label
  mldsa.keccak.Xof.with x first

/-- [varve::hash::bytes]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_keys_hash.varve.hash.bytes
  (N : Std.Usize) (h : mldsa.keccak.Xof) : Result (Array Std.U8 N) := do
  let out := Array.repeat N 0#u8
  let stream ← mldsa.keccak.Xof.finish h
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← mldsa.keccak.Stream.squeeze stream s
  ok (to_slice_mut_back s1)

/-- [varve::hash::keep]: loop body 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop_body]
def _root_.varve_keys_hash.varve.hash.keep_loop.body
  (b : Array Std.U8 24#usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Array.index_usize b i1
    let x ← lift (UScalar.cast .U16 i2)
    let i3 ← 3#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize b i4
    let y ← lift (UScalar.cast .U16 i5)
    let i6 ← 3#usize * i
    let i7 ← i6 + 2#usize
    let i8 ← Array.index_usize b i7
    let z ← lift (UScalar.cast .U16 i8)
    let i9 ← lift (y &&& 15#u16)
    let i10 ← i9 <<< 8#i32
    let first ← lift (x ||| i10)
    let i11 ← y >>> 4#i32
    let i12 ← z <<< 4#i32
    let second ← lift (i11 ||| i12)
    let i13 ← lift (UScalar.cast .U32 first)
    let b1 ← ct.open core.core.marker.CopyBool (i13 < varve.field.P)
    let (out1, iter2) ←
      if b1
      then
        do
        let i14 := alloc.vec.Vec.len out
        let v ← if i14 < n
                then alloc.vec.Vec.push out first
                else ok out
        ok (v, iter1)
      else ok (out, iter1)
    let i14 ← lift (UScalar.cast .U32 second)
    let b2 ← ct.open core.core.marker.CopyBool (i14 < varve.field.P)
    if b2
    then
      let i15 := alloc.vec.Vec.len out1
      if i15 < n
      then let out2 ← alloc.vec.Vec.push out1 second
           ok (cont (iter2, out2))
      else ok (cont (iter2, out1))
    else ok (cont (iter2, out1))

/-- [varve::hash::keep]: loop 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop]
def _root_.varve_keys_hash.varve.hash.keep_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 24#usize)
  (n : Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => varve.hash.keep_loop.body b n iter1 out1)
    (iter, out)

/-- [varve::hash::keep]:
    Source: 'varve/src/hash.rs' -/
@[reducible]
def _root_.varve_keys_hash.varve.hash.keep
  (b : Array Std.U8 24#usize) (n : Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  varve.hash.keep_loop { start := 0#usize, «end» := 8#usize } b n out

/-- [varve::hash::values]: loop body 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop_body]
def _root_.varve_keys_hash.varve.hash.values_loop.body
  (n : Std.Usize) (out : alloc.vec.Vec Std.U16) (stream : mldsa.keccak.Stream)
  :
  Result (ControlFlow ((alloc.vec.Vec Std.U16) × mldsa.keccak.Stream)
    (alloc.vec.Vec Std.U16))
  := do
  let i := alloc.vec.Vec.len out
  if i < n
  then
    let b := Array.repeat 24#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let b1 := to_slice_mut_back s1
    let out1 ← varve.hash.keep b1 n out
    ok (cont (out1, stream1))
  else ok (done out)

/-- [varve::hash::values]: loop 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop]
def _root_.varve_keys_hash.varve.hash.values_loop
  (n : Std.Usize) (out : alloc.vec.Vec Std.U16) (stream : mldsa.keccak.Stream)
  :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (out1, stream1) => varve.hash.values_loop.body n out1 stream1)
    (out, stream)

/-- [varve::hash::values]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_keys_hash.varve.hash.values
  (h : mldsa.keccak.Xof) (n : Std.Usize) : Result (alloc.vec.Vec Std.U16) := do
  let out := alloc.vec.Vec.with_capacity Std.U16 n
  let stream ← mldsa.keccak.Xof.finish h
  varve.hash.values_loop n out stream

/-- [varve_keys::hash::at_view]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.at_view
  (label : Slice Std.U8) (run : Array Std.U8 48#usize) (view : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let s ← lift (Array.to_slice run)
  let x ← varve.hash.start label s
  let i ← lift (UScalar.cast .U32 view)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  mldsa.keccak.Xof.with x s1

/-- [varve_keys::hash::batch]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.batch
  (table_root : Array Std.U8 48#usize) (number : Std.Usize)
  (faulty : Array Std.U8 16#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 98#u8, 97#u8, 116#u8, 99#u8, 104#u8
        ]))
  let s1 ← lift (Array.to_slice table_root)
  let x ← varve.hash.start s s1
  let i ← lift (UScalar.cast .U8 number)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let x1 ← mldsa.keccak.Xof.with x s2
  let s3 ← lift (Array.to_slice faulty)
  let x2 ← mldsa.keccak.Xof.with x1 s3
  varve.hash.bytes 48#usize x2

/-- [varve_keys::hash::go]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.go
  (counted : Array Std.U8 48#usize) (squares : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 103#u8, 111#u8
        ]))
  let s1 ← lift (Array.to_slice counted)
  let x ← varve.hash.start s s1
  let x1 ← mldsa.keccak.Xof.with x squares
  varve.hash.bytes 48#usize x1

/-- [varve_keys::hash::read]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.read (ids : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 114#u8, 101#u8, 97#u8, 100#u8
        ]))
  let x ← varve.hash.start s ids
  varve.hash.bytes 48#usize x

/-- [varve_keys::hash::key_leaf]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.key_leaf
  (run : Array Std.U8 48#usize) (view : Std.Usize) (leaf : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8
        ]))
  let x ← hash.at_view s run view
  let x1 ← mldsa.keccak.Xof.with x leaf
  varve.hash.bytes 48#usize x1

/-- [varve_keys::hash::keys_root]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.keys_root
  (sid : Array Std.U8 48#usize) (run : Array Std.U8 48#usize)
  (top : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 114#u8, 111#u8, 111#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let x ← varve.hash.start s s1
  let s2 ← lift (Array.to_slice run)
  let x1 ← mldsa.keccak.Xof.with x s2
  let s3 ← lift (Array.to_slice top)
  let x2 ← mldsa.keccak.Xof.with x1 s3
  varve.hash.bytes 48#usize x2

/-- [varve_keys::hash::shown]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.shown
  (table_root : Array Std.U8 48#usize) (keys_root : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 115#u8, 104#u8, 111#u8, 119#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice table_root)
  let x ← varve.hash.start s s1
  let s2 ← lift (Array.to_slice keys_root)
  let x1 ← mldsa.keccak.Xof.with x s2
  varve.hash.bytes 48#usize x1

/-- [varve_keys::hash::tag]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.tag
  (run : Array Std.U8 48#usize) (view : Std.Usize)
  (shared : Array Std.U8 32#usize) (label : Slice Std.U8)
  (capsule : Slice Std.U8) (message : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 116#u8, 97#u8, 103#u8
        ]))
  let x ← hash.at_view s run view
  let s1 ← lift (Array.to_slice shared)
  let h ← mldsa.keccak.Xof.with x s1
  let h1 ← mldsa.keccak.Xof.absorb_string h label
  let x1 ← mldsa.keccak.Xof.with h1 capsule
  let s2 ← lift (Array.to_slice message)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  varve.hash.bytes 32#usize x2

/-- [varve_keys::hash::mask]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.mask
  (shared : Array Std.U8 32#usize) (tag : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 109#u8, 97#u8, 115#u8, 107#u8
        ]))
  let s1 ← lift (Array.to_slice shared)
  let x ← varve.hash.start s s1
  let x1 ← mldsa.keccak.Xof.with x tag
  varve.hash.bytes 32#usize x1

/-- [varve_keys::hash::reject]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.reject
  (run : Array Std.U8 48#usize) (view : Std.Usize) (packed : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 114#u8, 101#u8, 106#u8, 101#u8, 99#u8, 116#u8
        ]))
  let x ← hash.at_view s run view
  let x1 ← mldsa.keccak.Xof.with x packed
  varve.hash.bytes 32#usize x1

/-- [varve_keys::hash::key_hash]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.key_hash (ek : Slice Std.U8) : Result (Array Std.U8 32#usize) := do
  let x ← mldsa.keccak.Xof.sha3_256
  let x1 ← mldsa.keccak.Xof.with x ek
  mldsa.keccak.Xof.digest32 x1

/-- [varve_keys::hash::matrix_entry]:
    Source: 'varve-keys/src/hash.rs' -/
def _root_.varve_keys_hash.hash.matrix_entry
  (rho : Slice Std.U8) (i : Std.Usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let x ← mldsa.keccak.Xof.shake128
  let x1 ← mldsa.keccak.Xof.with x rho
  let i1 ← lift (UScalar.cast .U8 j)
  let i2 ← lift (UScalar.cast .U8 i)
  let s ← lift (Array.to_slice (Array.make 2#usize [ i1, i2 ]))
  let x2 ← mldsa.keccak.Xof.with x1 s
  varve.hash.values x2 256#usize

end varve_keys_hash
