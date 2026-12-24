-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.CoreSrcSliceIter
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::statement::build::statement]: loop body 0:
    Source: 'aggregate/verify/src/statement/build.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.statement.build.statement_loop0.body
  (iter : core.array.iter.IntoIter (Slice Std.U64) 3#usize)
  (s : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.array.iter.IntoIter (Slice Std.U64) 3#usize) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iter
  match o with
  | none => ok (done s)
  | some part =>
    let s1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 s part
    ok (cont (iter1, s1))

/-- [aggregate_verify::statement::build::statement]: loop 0:
    Source: 'aggregate/verify/src/statement/build.rs' -/
@[rust_loop]
def _root_.aggregate_verify.statement.build.statement_loop0
  (iter : core.array.iter.IntoIter (Slice Std.U64) 3#usize)
  (s : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, s1) => statement.build.statement_loop0.body iter1 s1)
    (iter, s)

/-- [aggregate_verify::statement::build::statement]: loop body 1:
    Source: 'aggregate/verify/src/statement/build.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.statement.build.statement_loop1.body
  (s : alloc.vec.Vec Std.U64) :
  Result (ControlFlow (alloc.vec.Vec Std.U64) (alloc.vec.Vec Std.U64))
  := do
  let i := alloc.vec.Vec.len s
  let i1 ← i % 16#usize
  if i1 != 0#usize
  then let s1 ← alloc.vec.Vec.push s 0#u64
       ok (cont s1)
  else ok (done s)

/-- [aggregate_verify::statement::build::statement]: loop 1:
    Source: 'aggregate/verify/src/statement/build.rs' -/
@[rust_loop]
def _root_.aggregate_verify.statement.build.statement_loop1
  (s : alloc.vec.Vec Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  loop
    (fun s1 => statement.build.statement_loop1.body s1)
    s

/-- [aggregate_verify::statement::build::statement]: loop body 3:
    Source: 'aggregate/verify/src/statement/build.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.statement.build.statement_loop2_loop0.body
  (s : alloc.vec.Vec Std.U64) :
  Result (ControlFlow (alloc.vec.Vec Std.U64) (alloc.vec.Vec Std.U64))
  := do
  let i := alloc.vec.Vec.len s
  let i1 ← i % 16#usize
  if i1 != 0#usize
  then let s1 ← alloc.vec.Vec.push s 0#u64
       ok (cont s1)
  else ok (done s)

/-- [aggregate_verify::statement::build::statement]: loop 3:
    Source: 'aggregate/verify/src/statement/build.rs' -/
@[rust_loop]
def _root_.aggregate_verify.statement.build.statement_loop2_loop0
  (s : alloc.vec.Vec Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  loop
    (fun s1 => statement.build.statement_loop2_loop0.body s1)
    s

/-- [aggregate_verify::statement::build::statement]: loop body 2:
    Source: 'aggregate/verify/src/statement/build.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.statement.build.statement_loop2.body
  (per : Std.Usize)
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Chunks
  Std.U64)) (s : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.iter.adapters.enumerate.Enumerate
    (core.slice.iter.Chunks Std.U64)) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice
      Std.U64) iter
  match o with
  | none => ok (done s)
  | some p =>
    let (i, e) := p
    if i > 0#usize
    then
      let i1 ← i % per
      if i1 = 0#usize
      then
        let s1 ← statement.build.statement_loop2_loop0 s
        let s2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 s1 e
        ok (cont (iter1, s2))
      else
        let s1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 s e
        ok (cont (iter1, s1))
    else
      let s1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 s e
      ok (cont (iter1, s1))

/-- [aggregate_verify::statement::build::statement]: loop 2:
    Source: 'aggregate/verify/src/statement/build.rs' -/
@[rust_loop]
def _root_.aggregate_verify.statement.build.statement_loop2
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Chunks
  Std.U64)) (s : alloc.vec.Vec Std.U64) (per : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, s1) => statement.build.statement_loop2.body per iter1 s1)
    (iter, s)

/-- [aggregate_verify::statement::build::statement]:
    Source: 'aggregate/verify/src/statement/build.rs' -/
def _root_.aggregate_verify.statement.build.statement
  (D : Std.Usize) (level : Std.U64) (key : Slice Std.U64)
  (root : Slice Std.U64) (salt : Slice Std.U64) (acc : Slice Std.U64)
  (payload : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ 1#u64, level ] : Array
      Std.U64 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let iter ←
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 3#usize [ key, root, salt ])
  let s ← statement.build.statement_loop0 iter ret
  let s1 ← statement.build.statement_loop1 s
  let per ← 16#usize / D
  let c ← core.slice.Slice.chunks acc D
  let iter1 ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice
      Std.U64) c
  let s2 ← statement.build.statement_loop2 iter1 s1 per
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 s2 payload

end aggregate_verify
