-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Matrix
import Rust.FlatVerify203.Funs.Mldsa
import Rust.FlatVerify203.Funs.MldsaPlain
import Rust.FlatVerify203.Funs.OraclePlain
import Rust.FlatVerify203.Funs.Statement
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::keys::{aggregate_flat_verify_203::keys::Held}::keys]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.Held.impl.keys (self : keys.Held) : Result (Slice keys.Key) := do
  ok (alloc.vec.Vec.deref self.keys)

/-- [aggregate_flat_verify_203::keys::{aggregate_flat_verify_203::keys::Key}::has_short_matrix]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.Key.has_short_matrix (self : keys.Key) : Result Bool := do
  alloc.vec.Vec.is_empty Global self.matrix

/-- [aggregate_flat_verify_203::keys::address]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.address (tr : Array Std.U8 64#usize) : Result Std.U64 := do
  let i ← Array.index_usize tr 0#usize
  let i1 ← Array.index_usize tr 1#usize
  let i2 ← Array.index_usize tr 2#usize
  let i3 ← Array.index_usize tr 3#usize
  let i4 ← Array.index_usize tr 4#usize
  let i5 ← Array.index_usize tr 5#usize
  let i6 ← Array.index_usize tr 6#usize
  let i7 ← Array.index_usize tr 7#usize
  ok (core.num.U64.from_le_bytes
    (Array.make 8#usize [ i, i1, i2, i3, i4, i5, i6, i7 ]))

/-- [aggregate_flat_verify_203::keys::{aggregate_flat_verify_203::keys::Key}::address]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.Key.address (self : keys.Key) : Result Std.U64 := do
  keys.address self.tr

/-- [aggregate_flat_verify_203::keys::{aggregate_flat_verify_203::keys::Held}::digest]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.Held.impl.digest
  (self : keys.Held) : Result (Array Std.U64 8#usize) := do
  ok self.digest

/-- [aggregate_flat_verify_203::keys::MATRIX_BLOCKS]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.keys.MATRIX_BLOCKS : Result Std.Usize := matrix.DEGREE / 8#usize

/-- [aggregate_flat_verify_203::keys::MATRIX_BLOCK]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.keys.MATRIX_BLOCK : Std.Usize := 82#usize

/-- [aggregate_flat_verify_203::keys::{aggregate_flat_verify_203::keys::Key}::matrix_value]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.Key.matrix_value
  (self : keys.Key) (half : Std.Usize) (t : Std.Usize) : Result Std.U64 := do
  let i ← keys.MATRIX_BLOCKS
  let block ← t % i
  let i1 ← keys.MATRIX_BLOCKS
  let lane ← t / i1
  let i2 ← keys.MATRIX_BLOCK * block
  let i3 ← 40#usize * half
  let i4 ← i2 + i3
  let i5 ← 5#usize * lane
  let «at» ← i4 + i5
  let i6 ← keys.MATRIX_BLOCK * block
  let i7 ← i6 + 80#usize
  let i8 ← i7 + half
  let i9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.matrix i8
  let i10 ← i9 >>> lane
  let top ← i10 % 2#u8
  let i11 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.matrix «at»
  let i12 ← «at» + 1#usize
  let i13 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.matrix i12
  let i14 ← «at» + 2#usize
  let i15 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.matrix i14
  let i16 ← «at» + 3#usize
  let i17 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.matrix i16
  let i18 ← «at» + 4#usize
  let i19 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.matrix i18
  ok (core.num.U64.from_le_bytes
    (Array.make 8#usize [ i11, i13, i15, i17, i19, top, 0#u8, 0#u8 ]))

/-- [aggregate_flat_verify_203::keys::ROW_BLOCK]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.keys.ROW_BLOCK : Result Std.Usize := mldsa.K * 48#usize

/-- [aggregate_flat_verify_203::keys::row_at]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.row_at
  (k : Std.Usize) (m : Std.Usize) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← 16#usize * m
  let i2 ← i % 32#usize
  let i3 ← i2 / 2#usize
  let i4 ← i1 + i3
  let i5 ← keys.ROW_BLOCK
  let i6 ← i4 * i5
  let i7 ← 48#usize * k
  let i8 ← i6 + i7
  let i9 ← i % 2#usize
  let i10 ← i9 * 8#usize
  let i11 ← i / 32#usize
  let i12 ← i10 + i11
  let i13 ← 3#usize * i12
  i8 + i13

/-- [aggregate_flat_verify_203::keys::{aggregate_flat_verify_203::keys::Key}::value]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.Key.value
  (self : keys.Key) (k : Std.Usize) (m : Std.Usize) (i : Std.Usize) :
  Result Std.U32
  := do
  let «at» ← keys.row_at k m i
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.rows «at»
  let i2 ← «at» + 1#usize
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.rows i2
  let i4 ← «at» + 2#usize
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.rows i4
  ok (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i3, i5, 0#u8 ]))

/-- [aggregate_flat_verify_203::keys::put_half]: loop body 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.put_half_loop.body
  (block : Std.Usize) (half : Std.Usize) (values : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) (top : Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    Std.U8) ((Slice Std.U8) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bytes, top))
  | some lane =>
    let i ← keys.MATRIX_BLOCKS
    let i1 ← i * lane
    let i2 ← block + i1
    let x ← Slice.index_usize values i2
    let i3 ← keys.MATRIX_BLOCK * block
    let i4 ← 40#usize * half
    let i5 ← i3 + i4
    let i6 ← 5#usize * lane
    let «at» ← i5 + i6
    let i7 ← lift (UScalar.cast .U8 x)
    let bytes1 ← Slice.update bytes «at» i7
    let i8 ← x >>> 8#i32
    let i9 ← «at» + 1#usize
    let i10 ← lift (UScalar.cast .U8 i8)
    let bytes2 ← Slice.update bytes1 i9 i10
    let i11 ← x >>> 16#i32
    let i12 ← «at» + 2#usize
    let i13 ← lift (UScalar.cast .U8 i11)
    let bytes3 ← Slice.update bytes2 i12 i13
    let i14 ← x >>> 24#i32
    let i15 ← «at» + 3#usize
    let i16 ← lift (UScalar.cast .U8 i14)
    let bytes4 ← Slice.update bytes3 i15 i16
    let i17 ← x >>> 32#i32
    let i18 ← «at» + 4#usize
    let i19 ← lift (UScalar.cast .U8 i17)
    let s ← Slice.update bytes4 i18 i19
    let i20 ← x >>> 40#i32
    let i21 ← i20 % 2#u64
    let i22 ← lift (UScalar.cast .U8 i21)
    let i23 ← i22 <<< lane
    let top1 ← lift (top ||| i23)
    ok (cont (iter1, s, top1))

/-- [aggregate_flat_verify_203::keys::put_half]: loop 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.put_half_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (block : Std.Usize) (half : Std.Usize) (values : Slice Std.U64)
  (top : Std.U8) :
  Result ((Slice Std.U8) × Std.U8)
  := do
  loop
    (fun (iter1, bytes1, top1) => keys.put_half_loop.body block half values
      iter1 bytes1 top1)
    (iter, bytes, top)

/-- [aggregate_flat_verify_203::keys::put_half]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.put_half
  (bytes : Slice Std.U8) (block : Std.Usize) (half : Std.Usize)
  (values : Slice Std.U64) :
  Result (Slice Std.U8)
  := do
  let (bytes1, top) ←
    keys.put_half_loop { start := 0#usize, «end» := 8#usize } bytes block half
      values 0#u8
  let i ← keys.MATRIX_BLOCK * block
  let i1 ← i + 80#usize
  let i2 ← i1 + half
  Slice.update bytes1 i2 top

/-- [aggregate_flat_verify_203::keys::SPARE]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.keys.SPARE : Std.Usize := 64#usize

/-- [aggregate_flat_verify_203::keys::pack_matrix]: loop body 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.pack_matrix_loop.body
  (s : matrix.Matrix) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some block =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
    let s2 := alloc.vec.Vec.deref s.a
    let s3 ← keys.put_half s1 block 0#usize s2
    let bytes1 := deref_mut_back s3
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut bytes1)
    let s5 := alloc.vec.Vec.deref s.b
    let s6 ← keys.put_half s4 block 1#usize s5
    let bytes2 := deref_mut_back1 s6
    ok (cont (iter1, bytes2))

/-- [aggregate_flat_verify_203::keys::pack_matrix]: loop 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.pack_matrix_loop
  (iter : core.ops.range.Range Std.Usize) (s : matrix.Matrix)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => keys.pack_matrix_loop.body s iter1 bytes1)
    (iter, bytes)

/-- [aggregate_flat_verify_203::keys::pack_matrix]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.pack_matrix
  (matrix1 : Option matrix.Matrix) : Result (alloc.vec.Vec Std.U8) := do
  match matrix1 with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some s =>
    let i ← keys.MATRIX_BLOCKS
    let i1 ← keys.MATRIX_BLOCK * i
    let i2 ← i1 + keys.SPARE
    let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
    let i3 ← keys.MATRIX_BLOCKS
    keys.pack_matrix_loop { start := 0#usize, «end» := i3 } s bytes

/-- [aggregate_flat_verify_203::keys::put_entry]: loop body 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.put_entry_loop.body
  (k : Std.Usize) (m : Std.Usize) (p : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let «at» ← keys.row_at k m i
    let i1 ← Array.index_usize p i
    let i2 ← lift (UScalar.cast .U8 i1)
    let rows1 ← Slice.update rows «at» i2
    let i3 ← Array.index_usize p i
    let i4 ← i3 >>> 8#i32
    let i5 ← «at» + 1#usize
    let i6 ← lift (UScalar.cast .U8 i4)
    let rows2 ← Slice.update rows1 i5 i6
    let i7 ← Array.index_usize p i
    let i8 ← i7 >>> 16#i32
    let i9 ← «at» + 2#usize
    let i10 ← lift (UScalar.cast .U8 i8)
    let s ← Slice.update rows2 i9 i10
    ok (cont (iter1, s))

/-- [aggregate_flat_verify_203::keys::put_entry]: loop 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.put_entry_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U8) (k : Std.Usize)
  (m : Std.Usize) (p : Array Std.U32 256#usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, rows1) => keys.put_entry_loop.body k m p iter1 rows1)
    (iter, rows)

/-- [aggregate_flat_verify_203::keys::put_entry]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.keys.put_entry
  (rows : Slice Std.U8) (k : Std.Usize) (m : Std.Usize)
  (p : Array Std.U32 256#usize) :
  Result (Slice Std.U8)
  := do
  keys.put_entry_loop { start := 0#usize, «end» := mldsa.N } rows k m p

/-- [aggregate_flat_verify_203::keys::put_row]: loop body 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.put_row_loop.body
  (k : Std.Usize) (a : Array (Array Std.U32 256#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some m =>
    let a1 ← Array.index_usize a m
    let rows1 ← keys.put_entry rows k m a1
    ok (cont (iter1, rows1))

/-- [aggregate_flat_verify_203::keys::put_row]: loop 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.put_row_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U8) (k : Std.Usize)
  (a : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, rows1) => keys.put_row_loop.body k a iter1 rows1)
    (iter, rows)

/-- [aggregate_flat_verify_203::keys::put_row]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.put_row
  (rows : Slice Std.U8) (k : Std.Usize)
  (a : Array (Array Std.U32 256#usize) 5#usize) (t : Array Std.U32 256#usize) :
  Result (Slice Std.U8)
  := do
  let rows1 ← keys.put_row_loop { start := 0#usize, «end» := mldsa.L } rows k a
  keys.put_entry rows1 k mldsa.L t

/-- [aggregate_flat_verify_203::keys::ROW_BLOCKS]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.keys.ROW_BLOCKS : Result Std.Usize := do
  let i ← mldsa.L + 1#usize
  let i1 ← i * mldsa.N
  i1 / 16#usize

/-- [aggregate_flat_verify_203::keys::pack_rows]: loop body 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.pack_rows_loop.body
  (a : Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize)
  (t : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
    let a1 ← Array.index_usize a k
    let a2 ← Array.index_usize t k
    let s1 ← keys.put_row s k a1 a2
    let rows1 := deref_mut_back s1
    ok (cont (iter1, rows1))

/-- [aggregate_flat_verify_203::keys::pack_rows]: loop 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.pack_rows_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) (rows : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, rows1) => keys.pack_rows_loop.body a t iter1 rows1)
    (iter, rows)

/-- [aggregate_flat_verify_203::keys::pack_rows]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.pack_rows
  (a : Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← keys.ROW_BLOCK
  let i1 ← keys.ROW_BLOCKS
  let i2 ← i * i1
  let i3 ← i2 + keys.SPARE
  let rows ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  keys.pack_rows_loop { start := 0#usize, «end» := mldsa.K } a t rows

/-- [aggregate_flat_verify_203::keys::{aggregate_flat_verify_203::keys::Key}::pack]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.Key.pack
  (a : Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) (tr : Array Std.U8 64#usize)
  (s : Option matrix.Matrix) :
  Result keys.Key
  := do
  let v ← keys.pack_rows a t
  let v1 ← keys.pack_matrix s
  ok { rows := v, matrix := v1, tr }

/-- [aggregate_flat_verify_203::keys::plain::key]:
    Source: 'aggregate/flat-verify/src/keys/plain.rs' -/
def _root_.aggregate_flat_verify_203.keys.plain.key (pk : Array Std.U8 1952#usize) : Result keys.Key := do
  let s ← lift (Array.to_slice pk)
  let tr ← mldsa.hash.tr s
  let o ← mldsa.plain.expand_key pk
  match o with
  | none =>
    ok
      {
        rows := (alloc.vec.Vec.new Std.U8),
        matrix := (alloc.vec.Vec.new Std.U8),
        tr
      }
  | some p =>
    let (a, t) := p
    let i ← keys.address tr
    let o1 ← matrix.Matrix.of i
    keys.Key.pack a t tr o1

/-- [aggregate_flat_verify_203::keys::plain::expanded]: loop body 0:
    Source: 'aggregate/flat-verify/src/keys/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.plain.expanded_loop.body
  (keys1 : Slice keys.Key) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let k ← Slice.index_usize keys1 i
    let b ← alloc.vec.Vec.is_empty Global k.rows
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_flat_verify_203::keys::plain::expanded]: loop 0:
    Source: 'aggregate/flat-verify/src/keys/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.plain.expanded_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : Slice keys.Key) :
  Result Bool
  := do
  loop
    (fun iter1 => keys.plain.expanded_loop.body keys1 iter1)
    iter

/-- [aggregate_flat_verify_203::keys::plain::expanded]:
    Source: 'aggregate/flat-verify/src/keys/plain.rs' -/
def _root_.aggregate_flat_verify_203.keys.plain.expanded (keys1 : Slice keys.Key) : Result Bool := do
  let i := Slice.len keys1
  keys.plain.expanded_loop { start := 0#usize, «end» := i } keys1

/-- [aggregate_flat_verify_203::keys::plain::expand]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.plain.expand_loop.body
  (list : Slice (Array Std.U8 1952#usize))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec keys.Key) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keys.Key)) (alloc.vec.Vec keys.Key))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let a ← Slice.index_usize list i
    let k ← keys.plain.key a
    let all1 ← alloc.vec.Vec.push all k
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_203::keys::plain::expand]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.plain.expand_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (Array Std.U8 1952#usize)) (all : alloc.vec.Vec keys.Key) :
  Result (alloc.vec.Vec keys.Key)
  := do
  loop
    (fun (iter1, all1) => keys.plain.expand_loop.body list iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_203::keys::plain::expand]:
    Source: 'aggregate/flat-verify/src/keys/plain.rs' -/
def _root_.aggregate_flat_verify_203.keys.plain.expand
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (list : Slice (Array Std.U8 1952#usize)) (run1 : T0) :
  Result (core.result.Result (alloc.vec.Vec keys.Key) Refused)
  := do
  let i := Slice.len list
  let keys1 ←
    keys.plain.expand_loop { start := 0#usize, «end» := i } list
      (alloc.vec.Vec.new keys.Key)
  let s := alloc.vec.Vec.deref keys1
  let b ← keys.plain.expanded s
  if b
  then ok (core.result.Result.Ok keys1)
  else ok (core.result.Result.Err Refused.Unsupported)

/-- [aggregate_flat_verify_203::keys::MAX_KEYS]
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.keys.MAX_KEYS : Result Std.Usize := 1#usize <<< 10#i32

/-- [aggregate_flat_verify_203::keys::value_of_row]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.value_of_row (c : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  let i ← mldsa.K * mldsa.L
  if c < i
  then let i1 ← c % mldsa.L
       let i2 ← c / mldsa.L
       ok (i1, i2)
  else
    let i1 ← mldsa.L + 1#usize
    let i2 ← mldsa.K * i1
    if c < i2
    then let i3 ← mldsa.K * mldsa.L
         let i4 ← c - i3
         ok (mldsa.L, i4)
    else let i3 ← mldsa.L + 1#usize
         ok (i3, 0#usize)

/-- [aggregate_flat_verify_203::keys::wrong_length]: loop body 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.wrong_length_loop.body
  {T0 : Type} (coreconvertAsRefT0SliceU8Inst : core.convert.AsRef T0 (Slice
  Std.U8)) (list : Slice T0) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let t ← Slice.index_usize list i
    let s ← coreconvertAsRefT0SliceU8Inst.as_ref t
    let i1 := Slice.len s
    if i1 != mldsa.KEY_BYTES
    then ok (done o)
    else ok (cont iter1)

/-- [aggregate_flat_verify_203::keys::wrong_length]: loop 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.wrong_length_loop
  {T0 : Type} (coreconvertAsRefT0SliceU8Inst : core.convert.AsRef T0 (Slice
  Std.U8)) (iter : core.ops.range.Range Std.Usize) (list : Slice T0) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => keys.wrong_length_loop.body coreconvertAsRefT0SliceU8Inst
      list iter1)
    iter

/-- [aggregate_flat_verify_203::keys::wrong_length]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.wrong_length
  {T0 : Type} (coreconvertAsRefT0SliceU8Inst : core.convert.AsRef T0 (Slice
  Std.U8)) (list : Slice T0) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len list
  keys.wrong_length_loop coreconvertAsRefT0SliceU8Inst
    { start := 0#usize, «end» := i } list

/-- [aggregate_flat_verify_203::keys::copied]: loop body 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.copied_loop.body
  {T0 : Type} (coreconvertAsRefT0SliceU8Inst : core.convert.AsRef T0 (Slice
  Std.U8)) (list : Slice T0) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 1952#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 1952#usize))) (alloc.vec.Vec (Array Std.U8 1952#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let key := Array.repeat 1952#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut key)
    let t ← Slice.index_usize list i
    let s1 ← coreconvertAsRefT0SliceU8Inst.as_ref t
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let key1 := to_slice_mut_back s2
    let out1 ← alloc.vec.Vec.push out key1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::keys::copied]: loop 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.copied_loop
  {T0 : Type} (coreconvertAsRefT0SliceU8Inst : core.convert.AsRef T0 (Slice
  Std.U8)) (iter : core.ops.range.Range Std.Usize) (list : Slice T0)
  (out : alloc.vec.Vec (Array Std.U8 1952#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 1952#usize))
  := do
  loop
    (fun (iter1, out1) => keys.copied_loop.body coreconvertAsRefT0SliceU8Inst
      list iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::keys::copied]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.copied
  {T0 : Type} (coreconvertAsRefT0SliceU8Inst : core.convert.AsRef T0 (Slice
  Std.U8)) (list : Slice T0) :
  Result (alloc.vec.Vec (Array Std.U8 1952#usize))
  := do
  let i := Slice.len list
  keys.copied_loop coreconvertAsRefT0SliceU8Inst
    { start := 0#usize, «end» := i } list (alloc.vec.Vec.new (Array Std.U8
    1952#usize))

/-- [aggregate_flat_verify_203::keys::hashes]: loop body 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.keys.hashes_loop.body
  (keys1 : Slice keys.Key) (iter : core.ops.range.Range Std.Usize)
  (words1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words1)
  | some i =>
    let k ← Slice.index_usize keys1 i
    let s ← lift (Array.to_slice k.tr)
    let words2 ← statement.put_words words1 s
    ok (cont (iter1, words2))

/-- [aggregate_flat_verify_203::keys::hashes]: loop 0:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.keys.hashes_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : Slice keys.Key)
  (words1 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words2) => keys.hashes_loop.body keys1 iter1 words2)
    (iter, words1)

/-- [aggregate_flat_verify_203::keys::hashes]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.hashes (keys1 : Slice keys.Key) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len keys1
  keys.hashes_loop { start := 0#usize, «end» := i } keys1 (alloc.vec.Vec.new
    Std.U64)

/-- [aggregate_flat_verify_203::keys::{aggregate_flat_verify_203::keys::Held}::hold]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.Held.hold
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (list : Slice (Array Std.U8 1952#usize)) (run1 : T0) :
  Result (core.result.Result keys.Held Refused)
  := do
  let b ← core.slice.Slice.is_empty list
  if b
  then ok (core.result.Result.Err Refused.Unsupported)
  else
    let i := Slice.len list
    let i1 ← keys.MAX_KEYS
    if i > i1
    then ok (core.result.Result.Err Refused.Unsupported)
    else
      let b1 ← ext.tables_hold
      if b1
      then
        let r ← keys.plain.expand runRunnerInst list run1
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s := alloc.vec.Vec.deref val
          let v ← keys.hashes s
          let s1 := alloc.vec.Vec.deref v
          let a ← oracle.plain.list_name s1
          let digest ← oracle.plain.key_digest a list
          ok (core.result.Result.Ok { keys := val, digest })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keys.Held (core.convert.FromSame Refused) residual
      else ok (core.result.Result.Err Refused.Unsupported)

/-- [aggregate_flat_verify_203::keys::{aggregate_flat_verify_203::keys::Held}::hold_bytes]:
    Source: 'aggregate/flat-verify/src/keys.rs' -/
def _root_.aggregate_flat_verify_203.keys.Held.hold_bytes
  {T0 : Type} {T1 : Type} (coreconvertAsRefT0SliceU8Inst : core.convert.AsRef
  T0 (Slice Std.U8)) (runRunnerInst : run.Runner T1) (list : Slice T0)
  (run1 : T1) :
  Result (core.result.Result keys.Held Refused)
  := do
  let o ← keys.wrong_length coreconvertAsRefT0SliceU8Inst list
  match o with
  | none =>
    let i := Slice.len list
    let i1 ← keys.MAX_KEYS
    if i > i1
    then ok (core.result.Result.Err Refused.Unsupported)
    else
      let v ← keys.copied coreconvertAsRefT0SliceU8Inst list
      let s := alloc.vec.Vec.deref v
      keys.Held.hold runRunnerInst s run1
  | some index => ok (core.result.Result.Err (Refused.KeyLength index))

end aggregate_flat_verify_203
