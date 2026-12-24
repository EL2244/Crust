-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::statement::put_eights]: loop body 0:
    Source: 'aggregate/flat-verify/src/statement.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.statement.put_eights_loop.body
  (eights : Slice (Array Std.U8 8#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize eights i
    let i1 ← lift (core.num.U64.from_le_bytes a)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::statement::put_eights]: loop 0:
    Source: 'aggregate/flat-verify/src/statement.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.statement.put_eights_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (eights : Slice (Array Std.U8 8#usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => statement.put_eights_loop.body eights iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::statement::put_eights]:
    Source: 'aggregate/flat-verify/src/statement.rs' -/
def _root_.aggregate_flat_verify_registered.statement.put_eights
  (out : alloc.vec.Vec Std.U64) (eights : Slice (Array Std.U8 8#usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len eights
  statement.put_eights_loop { start := 0#usize, «end» := i } out eights

/-- [aggregate_flat_verify_registered::statement::put_words]:
    Source: 'aggregate/flat-verify/src/statement.rs' -/
def _root_.aggregate_flat_verify_registered.statement.put_words
  (out : alloc.vec.Vec Std.U64) (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (s, _) ← core.slice.Slice.as_chunks 8#usize bytes
  statement.put_eights out s

/-- [aggregate_flat_verify_registered::statement::SALT]
    Source: 'aggregate/flat-verify/src/statement.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.statement.SALT : Std.Usize := 4#usize

/-- [aggregate_flat_verify_registered::statement::words]:
    Source: 'aggregate/flat-verify/src/statement.rs' -/
def _root_.aggregate_flat_verify_registered.statement.words
  (bytes : Slice Std.U8) : Result (alloc.vec.Vec Std.U64) := do
  statement.put_words (alloc.vec.Vec.new Std.U64) bytes

/-- [aggregate_flat_verify_registered::statement::formatted]:
    Source: 'aggregate/flat-verify/src/statement.rs' -/
def _root_.aggregate_flat_verify_registered.statement.formatted
  (context : Slice Std.U8) (text : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len context
  if i > 255#usize
  then ok none
  else
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 0#u8
    let i1 := Slice.len context
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 context
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 text
    ok (some out3)

end aggregate_flat_verify_registered
