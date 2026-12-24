-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamples.Types
import Rust.GlazeSamples.Models
import Rust.GlazeSamples.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::beside::put]:
    Source: 'glaze/lasting-samples/src/beside.rs' -/
def _root_.glaze_lasting_samples.beside.put
  (message : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len message
  let i1 ← lift (UScalar.cast .U16 i)
  let a ← lift (core.num.U16.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 message

/-- [glaze_lasting_samples::beside::end]:
    Source: 'glaze/lasting-samples/src/beside.rs' -/
def _root_.glaze_lasting_samples.beside.end
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result (Option Std.Usize) := do
  let i := Slice.len bytes
  let i1 ← «at» + 2#usize
  if i < i1
  then ok none
  else
    let i2 ← «at» + 2#usize
    let i3 ← Slice.index_usize bytes «at»
    let i4 ← «at» + 1#usize
    let i5 ← Slice.index_usize bytes i4
    let i6 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i3, i5 ]))
    let i7 ← lift (UScalar.cast .Usize i6)
    let «end» ← i2 + i7
    let i8 := Slice.len bytes
    if i8 < «end»
    then ok none
    else ok (some «end»)

/-- [glaze_lasting_samples::beside::spans]: loop body 0:
    Source: 'glaze/lasting-samples/src/beside.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.beside.spans_loop.body
  (bytes : Slice Std.U8) (count : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (fits : Bool) :
  Result (ControlFlow ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize ×
    Bool) ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize × Bool))
  := do
  if fits
  then
    let i := alloc.vec.Vec.len out
    if i < count
    then
      let o ← beside.end bytes «at»
      match o with
      | none => ok (cont (out, «at», false))
      | some «end» =>
        let i1 ← «at» + 2#usize
        let out1 ← alloc.vec.Vec.push out (i1, «end»)
        ok (cont (out1, «end», true))
    else ok (done (out, «at», true))
  else ok (done (out, «at», false))

/-- [glaze_lasting_samples::beside::spans]: loop 0:
    Source: 'glaze/lasting-samples/src/beside.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.beside.spans_loop
  (bytes : Slice Std.U8) (count : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (fits : Bool) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize × Bool)
  := do
  loop
    (fun (out1, at1, fits1) => beside.spans_loop.body bytes count out1 at1
      fits1)
    (out, «at», fits)

/-- [glaze_lasting_samples::beside::spans]:
    Source: 'glaze/lasting-samples/src/beside.rs' -/
def _root_.glaze_lasting_samples.beside.spans
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let out := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) count
  let (out1, «at», fits) ← beside.spans_loop bytes count out 0#usize true
  if fits
  then let i := Slice.len bytes
       if «at» = i
       then ok (some out1)
       else ok none
  else ok none

end glaze_lasting_samples
