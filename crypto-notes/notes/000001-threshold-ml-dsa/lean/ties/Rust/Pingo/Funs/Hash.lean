-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::hash::number]:
    Source: 'glaze/shared/src/hash.rs' -/
def _root_.pingo.hash.number (x : Std.Usize) : Result (Array Std.U8 2#usize) := do
  let i ← lift (UScalar.cast .U16 x)
  ok (core.num.U16.to_le_bytes i)

/-- [pingo::hash::absorb]:
    Source: 'glaze/shared/src/hash.rs' -/
def _root_.pingo.hash.absorb
  (x : mldsa.keccak.Xof) (parts : Slice (Slice Std.U8)) («from» : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let x1 ← mldsa.keccak.Xof.absorb_string x s
    let i1 ← «from» + 1#usize
    hash.absorb x1 parts i1
  else ok x
partial_fixpoint

/-- [pingo::hash::xof]:
    Source: 'glaze/shared/src/hash.rs' -/
def _root_.pingo.hash.xof
  (label : Str) (parts : Slice (Slice Std.U8)) :
  Result mldsa.keccak.Stream
  := do
  let s ← core.str.Str.as_bytes label
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← hash.absorb x parts 0#usize
  mldsa.keccak.Xof.finish x1

/-- [pingo::hash::absorb_all]: loop body 0:
    Source: 'glaze/shared/src/hash.rs' -/
@[rust_loop_body]
def _root_.pingo.hash.absorb_all_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ← Slice.index_usize parts i
    let s := alloc.vec.Vec.deref v
    let x1 ← mldsa.keccak.Xof.absorb_string x s
    ok (cont (iter1, x1))

/-- [pingo::hash::absorb_all]: loop 0:
    Source: 'glaze/shared/src/hash.rs' -/
@[rust_loop]
def _root_.pingo.hash.absorb_all_loop
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => hash.absorb_all_loop.body parts iter1 x1)
    (iter, x)

/-- [pingo::hash::absorb_all]:
    Source: 'glaze/shared/src/hash.rs' -/
def _root_.pingo.hash.absorb_all
  (x : mldsa.keccak.Xof) (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result mldsa.keccak.Xof
  := do
  let i := Slice.len parts
  hash.absorb_all_loop { start := 0#usize, «end» := i } x parts

/-- [pingo::hash::xof_two]:
    Source: 'glaze/shared/src/hash.rs' -/
def _root_.pingo.hash.xof_two
  (label : Str) (parts : Slice (Slice Std.U8))
  (more : Slice (alloc.vec.Vec Std.U8)) :
  Result mldsa.keccak.Stream
  := do
  let s ← core.str.Str.as_bytes label
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← hash.absorb x parts 0#usize
  let x2 ← hash.absorb_all x1 more
  mldsa.keccak.Xof.finish x2

/-- [pingo::hash::bytes]:
    Source: 'glaze/shared/src/hash.rs' -/
def _root_.pingo.hash.bytes
  (N : Std.Usize) (label : Str) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  let s ← hash.xof label parts
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [pingo::hash::digest]:
    Source: 'glaze/shared/src/hash.rs' -/
def _root_.pingo.hash.digest
  (label : Str) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  hash.bytes 64#usize label parts

/-- [pingo::hash::field]:
    Source: 'glaze/shared/src/hash.rs' -/
def _root_.pingo.hash.field
  (s : mldsa.keccak.Stream) : Result (field.Fe × mldsa.keccak.Stream) := do
  let b := Array.repeat 32#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let b1 := to_slice_mut_back s3
  let f ← field.Fe.of_stream b1
  ok (f, s2)

end pingo
