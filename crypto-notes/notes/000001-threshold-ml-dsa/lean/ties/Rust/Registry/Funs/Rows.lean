-- Written by code/translate.sh from the crate aggregate-registry. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Registry.Types
import Rust.Registry.Ext
import Rust.Registry.Funs.Code
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_registry

variable [X : Ext]

/-- [aggregate_registry::rows::KEY_BYTES]
    Source: 'aggregate/registry/src/rows.rs' -/
@[global_simps, irreducible] def _root_.aggregate_registry.rows.KEY_BYTES : Std.Usize := 1952#usize

/-- [aggregate_registry::rows::KEY_ROWS]
    Source: 'aggregate/registry/src/rows.rs' -/
@[global_simps, irreducible] def _root_.aggregate_registry.rows.KEY_ROWS : Std.Usize := 37#usize

/-- [aggregate_registry::rows::MATRIX_ROWS]
    Source: 'aggregate/registry/src/rows.rs' -/
@[global_simps, irreducible] def _root_.aggregate_registry.rows.MATRIX_ROWS : Std.Usize := 36#usize

/-- [aggregate_registry::rows::ABSENT]
    Source: 'aggregate/registry/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_registry.rows.ABSENT : Array Std.U8 20#usize :=
  Array.make 20#usize [
    97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
    47#u8, 97#u8, 98#u8, 115#u8, 101#u8, 110#u8, 116#u8, 45#u8, 107#u8, 101#u8,
    121#u8
    ]

/-- [aggregate_registry::rows::negated]: loop body 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.negated_loop.body
  (t1 : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (row : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some u =>
    let i ← Array.index_usize t1 u
    let i1 ← lift (core.convert.num.FromU64U32.from i)
    let i2 ← i1 <<< 13#i32
    let i3 ← code.Q0 - i2
    let i4 ← i3 % code.Q0
    let i5 ← lift (UScalar.cast .U32 i4)
    let a ← Array.update row u i5
    ok (cont (iter1, a))

/-- [aggregate_registry::rows::negated]: loop 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.negated_loop
  (iter : core.ops.range.Range Std.Usize) (t1 : Array Std.U32 256#usize)
  (row : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, row1) => rows.negated_loop.body t1 iter1 row1)
    (iter, row)

/-- [aggregate_registry::rows::negated]:
    Source: 'aggregate/registry/src/rows.rs' -/
def _root_.aggregate_registry.rows.negated
  (t1 : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  let row := Array.repeat 256#usize 0#u32
  rows.negated_loop { start := 0#usize, «end» := 256#usize } t1 row

/-- [aggregate_registry::rows::half_bytes]: loop body 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.half_bytes_loop.body
  (tr : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (row : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some u =>
    let i ← u / 2#usize
    let i1 ← Array.index_usize tr i
    let i2 ← u % 2#usize
    let i3 ← 4#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← lift (i4 &&& 15#u8)
    let i6 ← lift (core.convert.num.FromU32U8.from i5)
    let a ← Array.update row u i6
    ok (cont (iter1, a))

/-- [aggregate_registry::rows::half_bytes]: loop 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.half_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (tr : Array Std.U8 64#usize)
  (row : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, row1) => rows.half_bytes_loop.body tr iter1 row1)
    (iter, row)

/-- [aggregate_registry::rows::half_bytes]:
    Source: 'aggregate/registry/src/rows.rs' -/
def _root_.aggregate_registry.rows.half_bytes
  (tr : Array Std.U8 64#usize) : Result (Array Std.U32 256#usize) := do
  let row := Array.repeat 256#usize 0#u32
  rows.half_bytes_loop { start := 0#usize, «end» := 128#usize } tr row

/-- [aggregate_registry::rows::push_matrix_row]: loop body 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.push_matrix_row_loop.body
  (row : Array (Array Std.U32 256#usize) 7#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let a ← Array.index_usize row s
    let a1 ← mldsa.ring.intt a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [aggregate_registry::rows::push_matrix_row]: loop 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.push_matrix_row_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize))
  (row : Array (Array Std.U32 256#usize) 7#usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => rows.push_matrix_row_loop.body row iter1 out1)
    (iter, out)

/-- [aggregate_registry::rows::push_matrix_row]:
    Source: 'aggregate/registry/src/rows.rs' -/
@[reducible]
def _root_.aggregate_registry.rows.push_matrix_row
  (out : alloc.vec.Vec (Array Std.U32 256#usize))
  (row : Array (Array Std.U32 256#usize) 7#usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  rows.push_matrix_row_loop { start := 0#usize, «end» := 5#usize } out row

/-- [aggregate_registry::rows::push_key]: loop body 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.push_key_loop0.body
  (a : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let a1 ← Array.index_usize a.rows r
    let out1 ← rows.push_matrix_row out a1
    ok (cont (iter1, out1))

/-- [aggregate_registry::rows::push_key]: loop 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.push_key_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (a : mldsa.ring.Matrix) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => rows.push_key_loop0.body a iter1 out1)
    (iter, out)

/-- [aggregate_registry::rows::push_key]: loop body 1:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.push_key_loop1.body
  (t1 : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let a ← Array.index_usize t1 r
    let a1 ← rows.negated a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [aggregate_registry::rows::push_key]: loop 1:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.push_key_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize))
  (t1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => rows.push_key_loop1.body t1 iter1 out1)
    (iter, out)

/-- [aggregate_registry::rows::push_key]:
    Source: 'aggregate/registry/src/rows.rs' -/
def _root_.aggregate_registry.rows.push_key
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (key : Slice Std.U8)
  (last : Array Std.U32 256#usize) :
  Result (Bool × (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let t1 := Array.repeat 6#usize a
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut t1)
  let (rho, s1) ← mldsa.encode.pk_decode mldsa.params.Set.MlDsa65 key s
  let (a1, whole) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 rho
  let t11 := to_slice_mut_back s1
  let out1 ← rows.push_key_loop0 { start := 0#usize, «end» := 6#usize } out a1
  let out2 ←
    rows.push_key_loop1 { start := 0#usize, «end» := 6#usize } out1 t11
  let out3 ← alloc.vec.Vec.push out2 last
  ok (whole, out3)

/-- [aggregate_registry::rows::residues]: loop body 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.residues_loop.body
  (Q : Std.U64) (entry : Array Std.U64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some u =>
    let i ← Array.index_usize entry u
    let i1 ← i % Q
    let i2 ← lift (UScalar.cast .U32 i1)
    let a ← Array.update row u i2
    ok (cont (iter1, a))

/-- [aggregate_registry::rows::residues]: loop 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.residues_loop
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (entry : Array Std.U64 256#usize) (row : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, row1) => rows.residues_loop.body Q entry iter1 row1)
    (iter, row)

/-- [aggregate_registry::rows::residues]:
    Source: 'aggregate/registry/src/rows.rs' -/
def _root_.aggregate_registry.rows.residues
  (Q : Std.U64) (entry : Array Std.U64 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let row := Array.repeat 256#usize 0#u32
  rows.residues_loop Q { start := 0#usize, «end» := 256#usize } entry row

/-- [aggregate_registry::rows::push_matrix]: loop body 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.push_matrix_loop.body
  (m : aggregate_digest.matrix.KeyMatrix)
  (iter : core.ops.range.Range Std.Usize) (rows1 : rows.Rows) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rows.Rows) rows.Rows)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows1)
  | some i =>
    let a ← aggregate_digest.matrix.KeyMatrix.impl.entries m
    let a1 ← Array.index_usize a i
    let a2 ← rows.residues 8380417#u64 a1
    let v ← alloc.vec.Vec.push rows1.first a2
    let a3 ← aggregate_digest.matrix.KeyMatrix.impl.entries m
    let a4 ← Array.index_usize a3 i
    let a5 ← rows.residues 8257537#u64 a4
    let v1 ← alloc.vec.Vec.push rows1.second a5
    ok (cont (iter1, { rows1 with first := v, second := v1 }))

/-- [aggregate_registry::rows::push_matrix]: loop 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.push_matrix_loop
  (iter : core.ops.range.Range Std.Usize) (rows1 : rows.Rows)
  (m : aggregate_digest.matrix.KeyMatrix) :
  Result rows.Rows
  := do
  loop
    (fun (iter1, rows2) => rows.push_matrix_loop.body m iter1 rows2)
    (iter, rows1)

/-- [aggregate_registry::rows::push_matrix]:
    Source: 'aggregate/registry/src/rows.rs' -/
@[reducible]
def _root_.aggregate_registry.rows.push_matrix
  (rows1 : rows.Rows) (m : aggregate_digest.matrix.KeyMatrix) :
  Result rows.Rows
  := do
  rows.push_matrix_loop { start := 0#usize, «end» := rows.MATRIX_ROWS } rows1 m

/-- [aggregate_registry::rows::push_index]:
    Source: 'aggregate/registry/src/rows.rs' -/
def _root_.aggregate_registry.rows.push_index
  (rows1 : rows.Rows) (key : Array Std.U8 1952#usize) :
  Result (Bool × rows.Rows)
  := do
  let s ← lift (Array.to_slice key)
  let a ← aggregate_digest.matrix.address s
  let a1 ← aggregate_digest.matrix.stream a
  let o ← aggregate_digest.matrix.matrix_of a1
  match o with
  | none => ok (false, rows1)
  | some m =>
    let rows2 ← rows.push_matrix rows1 m
    let s1 ← lift (Array.to_slice key)
    let s2 ← lift (Array.to_slice key)
    let a2 ← mldsa.hash.tr s2
    let a3 ← rows.half_bytes a2
    let (b, v) ← rows.push_key rows2.keys s1 a3
    ok (b, { rows2 with keys := v })

/-- [aggregate_registry::rows::absent]: loop body 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.absent_loop.body
  (iter : core.ops.range.Range Std.Usize) (last : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some u => let a ← Array.update last u 16#u32
              ok (cont (iter1, a))

/-- [aggregate_registry::rows::absent]: loop 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.absent_loop
  (iter : core.ops.range.Range Std.Usize) (last : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, last1) => rows.absent_loop.body iter1 last1)
    (iter, last)

/-- [aggregate_registry::rows::absent]:
    Source: 'aggregate/registry/src/rows.rs' -/
def _root_.aggregate_registry.rows.absent
  : Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × Bool) := do
  let key := Array.repeat 1952#usize 0#u8
  let x ← mldsa.keccak.Xof.shake256
  let s ← lift (Array.to_slice rows.ABSENT)
  let x1 ← mldsa.keccak.Xof.with x s
  let s1 ← mldsa.keccak.Xof.finish x1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut key)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let last := Array.repeat 256#usize 0#u32
  let key1 := to_slice_mut_back s3
  let last1 ← rows.absent_loop { start := 0#usize, «end» := 128#usize } last
  let s4 ← lift (Array.to_slice key1)
  let (whole, out) ←
    rows.push_key (alloc.vec.Vec.new (Array Std.U32 256#usize)) s4 last1
  ok (out, whole)

/-- [aggregate_registry::rows::rows]: loop body 1:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.rows_loop0_loop0.body
  (empty : alloc.vec.Vec (Array Std.U32 256#usize))
  (zero : aggregate_digest.matrix.KeyMatrix)
  (iter : core.ops.range.Range Std.Usize) (rows1 : rows.Rows) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rows.Rows) rows.Rows)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows1)
  | some _ =>
    let rows2 ← rows.push_matrix rows1 zero
    let s := alloc.vec.Vec.deref empty
    let v ←
      alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
        core.clone.CloneU32) rows2.keys s
    ok (cont (iter1, { rows2 with keys := v }))

/-- [aggregate_registry::rows::rows]: loop 1:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (rows1 : rows.Rows)
  (empty : alloc.vec.Vec (Array Std.U32 256#usize))
  (zero : aggregate_digest.matrix.KeyMatrix) :
  Result rows.Rows
  := do
  loop
    (fun (iter1, rows2) => rows.rows_loop0_loop0.body empty zero iter1 rows2)
    (iter, rows1)

/-- [aggregate_registry::rows::rows]: loop body 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.rows.rows_loop0.body
  (keys : Slice (Array Std.U8 1952#usize)) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows1 : rows.Rows) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rows.Rows)
    (core.result.Result rows.Rows Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let (empty, whole) ← rows.absent
    if whole
    then
      let zero ← aggregate_digest.matrix.KeyMatrix.zero
      let i := Slice.len keys
      let rows2 ←
        rows.rows_loop0_loop0 { start := i, «end» := size } rows1 empty zero
      ok (done (core.result.Result.Ok rows2))
    else let i := Slice.len keys
         ok (done (core.result.Result.Err i))
  | some i =>
    let a ← Slice.index_usize keys i
    let (b, rows2) ← rows.push_index rows1 a
    if b
    then ok (cont (iter1, rows2))
    else ok (done (core.result.Result.Err i))

/-- [aggregate_registry::rows::rows]: loop 0:
    Source: 'aggregate/registry/src/rows.rs' -/
@[rust_loop]
def _root_.aggregate_registry.rows.rows_loop0
  (iter : core.ops.range.Range Std.Usize)
  (keys : Slice (Array Std.U8 1952#usize)) (size : Std.Usize)
  (rows1 : rows.Rows) :
  Result (core.result.Result rows.Rows Std.Usize)
  := do
  loop
    (fun (iter1, rows2) => rows.rows_loop0.body keys size iter1 rows2)
    (iter, rows1)

/-- [aggregate_registry::rows::rows]:
    Source: 'aggregate/registry/src/rows.rs' -/
def _root_.aggregate_registry.rows.rows
  (keys : Slice (Array Std.U8 1952#usize)) (size : Std.Usize) :
  Result (core.result.Result rows.Rows Std.Usize)
  := do
  let i := Slice.len keys
  rows.rows_loop0 { start := 0#usize, «end» := i } keys size
    {
      keys := (alloc.vec.Vec.new (Array Std.U32 256#usize)),
      first := (alloc.vec.Vec.new (Array Std.U32 256#usize)),
      second := (alloc.vec.Vec.new (Array Std.U32 256#usize))
    }

end aggregate_registry
