-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::hash::uniforms]: loop body 0:
    Source: 'gyre-helped/src/hash.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hash.uniforms_loop.body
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
def _root_.gyre_helped.hash.uniforms_loop
  (iter : core.ops.range.Range Std.Usize) (stream : hash.Stream)
  (out : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × hash.Stream)
  := do
  loop
    (fun (iter1, stream1, out1) => hash.uniforms_loop.body iter1 stream1 out1)
    (iter, stream, out)

/-- [gyre_helped::hash::uniforms]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped.hash.uniforms
  (stream : hash.Stream) (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × hash.Stream)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  hash.uniforms_loop { start := 0#usize, «end» := n } stream out

end gyre_helped
