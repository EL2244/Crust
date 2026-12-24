-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped_hash

/-- [gyre_helped::hash::{gyre_helped::hash::Stream}::squeeze]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped_hash.hash.Stream.squeeze
  (self : hash.Stream) (out : Slice Std.U8) :
  Result (hash.Stream × (Slice Std.U8))
  := do
  let (s, out1) ← mldsa.keccak.Stream.squeeze self out
  ok (s, out1)

/-- [gyre_helped::hash::absorb_from]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped_hash.hash.absorb_from
  (xof : mldsa.keccak.Xof) (parts : Slice (Slice Std.U8)) («from» : Std.Usize)
  :
  Result mldsa.keccak.Xof
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let xof1 ← mldsa.keccak.Xof.absorb_string xof s
    let i1 ← «from» + 1#usize
    hash.absorb_from xof1 parts i1
  else ok xof
partial_fixpoint

/-- [gyre_helped::hash::stream]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped_hash.hash.stream
  (label : Slice Std.U8) (parts : Slice (Slice Std.U8)) :
  Result hash.Stream
  := do
  let xof ← mldsa.keccak.Xof.labelled label
  let xof1 ← hash.absorb_from xof parts 0#usize
  let s ← mldsa.keccak.Xof.finish xof1
  ok s

/-- [gyre_helped::hash::digest]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped_hash.hash.digest
  (label : Slice Std.U8) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let s ← hash.stream label parts
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← hash.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [gyre_helped::hash::short]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped_hash.hash.short
  (label : Slice Std.U8) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let s ← hash.stream label parts
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← hash.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [gyre_helped::hash::uniform]: loop body 0:
    Source: 'gyre-helped/src/hash.rs' -/
@[rust_loop_body]
def _root_.gyre_helped_hash.hash.uniform_loop.body
  (stream : hash.Stream) :
  Result (ControlFlow hash.Stream (Std.U32 × hash.Stream))
  := do
  let b := Array.repeat 3#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (stream1, s1) ← hash.Stream.squeeze stream s
  let b1 := to_slice_mut_back s1
  let i ← Array.index_usize b1 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← Array.index_usize b1 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← i3 <<< 8#i32
  let i5 ← lift (i1 ||| i4)
  let i6 ← Array.index_usize b1 2#usize
  let i7 ← lift (i6 &&& 127#u8)
  let i8 ← lift (UScalar.cast .U32 i7)
  let i9 ← i8 <<< 16#i32
  let v ← lift (i5 ||| i9)
  let b2 ← ct.open core.core.marker.CopyBool (v < mldsa.ring.Q)
  if b2
  then ok (done (v, stream1))
  else ok (cont stream1)

/-- [gyre_helped::hash::uniform]: loop 0:
    Source: 'gyre-helped/src/hash.rs' -/
@[rust_loop]
def _root_.gyre_helped_hash.hash.uniform_loop
  (stream : hash.Stream) : Result (Std.U32 × hash.Stream) := do
  loop
    (fun stream1 => hash.uniform_loop.body stream1)
    stream

/-- [gyre_helped::hash::uniform]:
    Source: 'gyre-helped/src/hash.rs' -/
@[reducible]
def _root_.gyre_helped_hash.hash.uniform (stream : hash.Stream) : Result (Std.U32 × hash.Stream) := do
  hash.uniform_loop stream

/-- [gyre_helped::hash::uniforms]: loop body 0:
    Source: 'gyre-helped/src/hash.rs' -/
@[rust_loop_body]
def _root_.gyre_helped_hash.hash.uniforms_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : hash.Stream)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) × hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, stream))
  | some _ =>
    let (i, stream1) ← hash.uniform stream
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, stream1, out1))

/-- [gyre_helped::hash::uniforms]: loop 0:
    Source: 'gyre-helped/src/hash.rs' -/
@[rust_loop]
def _root_.gyre_helped_hash.hash.uniforms_loop
  (iter : core.ops.range.Range Std.Usize) (stream : hash.Stream)
  (out : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × hash.Stream)
  := do
  loop
    (fun (iter1, stream1, out1) => hash.uniforms_loop.body iter1 stream1 out1)
    (iter, stream, out)

/-- [gyre_helped::hash::uniforms]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped_hash.hash.uniforms
  (stream : hash.Stream) (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × hash.Stream)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  hash.uniforms_loop { start := 0#usize, «end» := n } stream out

/-- [gyre_helped::hash::values]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped_hash.hash.values
  (label : Slice Std.U8) (parts : Slice (Slice Std.U8)) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← hash.stream label parts
  let (v, _) ← hash.uniforms s n
  ok v

/-- [gyre_helped::hash::bytes_of]: loop body 0:
    Source: 'gyre-helped/src/hash.rs' -/
@[rust_loop_body]
def _root_.gyre_helped_hash.hash.bytes_of_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let i3 ← Slice.index_usize values i
    let i4 ← i3 >>> 8#i32
    let i5 ← lift (UScalar.cast .U8 i4)
    let out2 ← alloc.vec.Vec.push out1 i5
    let i6 ← Slice.index_usize values i
    let i7 ← i6 >>> 16#i32
    let i8 ← lift (UScalar.cast .U8 i7)
    let out3 ← alloc.vec.Vec.push out2 i8
    ok (cont (iter1, out3))

/-- [gyre_helped::hash::bytes_of]: loop 0:
    Source: 'gyre-helped/src/hash.rs' -/
@[rust_loop]
def _root_.gyre_helped_hash.hash.bytes_of_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => hash.bytes_of_loop.body values iter1 out1)
    (iter, out)

/-- [gyre_helped::hash::bytes_of]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped_hash.hash.bytes_of
  (values : Slice Std.U32) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len values
  let i1 ← 3#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len values
  hash.bytes_of_loop { start := 0#usize, «end» := i2 } values out

end gyre_helped_hash
