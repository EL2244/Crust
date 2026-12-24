-- Written by code/translate.sh from the crate aggregate-digest. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Digest.Types
import Rust.Digest.Ext
import Rust.Digest.Funs.Ring
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_digest

variable [X : Ext]

/-- [aggregate_digest::matrix::STREAM_BYTES]
    Source: 'aggregate/digest/src/matrix.rs' -/
@[global_simps, irreducible] def _root_.aggregate_digest.matrix.STREAM_BYTES : Std.Usize := 57936#usize

/-- [aggregate_digest::matrix::DRAWS]
    Source: 'aggregate/digest/src/matrix.rs' -/
@[global_simps, irreducible] def _root_.aggregate_digest.matrix.DRAWS : Std.Usize := 9656#usize

/-- [aggregate_digest::matrix::VALUES]
    Source: 'aggregate/digest/src/matrix.rs' -/
@[global_simps, irreducible] def _root_.aggregate_digest.matrix.VALUES : Std.Usize := 9216#usize

/-- [aggregate_digest::matrix::LOW]
    Source: 'aggregate/digest/src/matrix.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.matrix.LOW : Result Std.U64 := 1#u64 <<< 46#i32

/-- [aggregate_digest::matrix::LABEL]
    Source: 'aggregate/digest/src/matrix.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.matrix.LABEL : Array Std.U8 16#usize :=
  Array.make 16#usize [
    97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
    47#u8, 109#u8, 97#u8, 116#u8, 114#u8, 105#u8, 120#u8
    ]

/-- [aggregate_digest::matrix::{impl core::clone::Clone for aggregate_digest::matrix::KeyMatrix}::clone]:
    Source: 'aggregate/digest/src/matrix.rs' -/
def _root_.aggregate_digest.matrix.KeyMatrix.Insts.CoreCloneClone.clone
  (self : matrix.KeyMatrix) : Result matrix.KeyMatrix := do
  let a ←
    core.array.CloneArray.clone (core.clone.CloneArray 256#usize
      core.clone.CloneU64) self.entries
  ok { entries := a }

/-- Trait implementation: [aggregate_digest::matrix::{impl core::clone::Clone for aggregate_digest::matrix::KeyMatrix}]
    Source: 'aggregate/digest/src/matrix.rs' -/
@[reducible]
def _root_.aggregate_digest.matrix.KeyMatrix.Insts.CoreCloneClone : core.clone.Clone matrix.KeyMatrix
  := {
  clone := matrix.KeyMatrix.Insts.CoreCloneClone.clone
}

/-- [aggregate_digest::matrix::{aggregate_digest::matrix::KeyMatrix}::zero]:
    Source: 'aggregate/digest/src/matrix.rs' -/
def _root_.aggregate_digest.matrix.KeyMatrix.zero : Result matrix.KeyMatrix := do
  let a := Array.repeat 256#usize 0#u64
  let a1 := Array.repeat 36#usize a
  ok { entries := a1 }

/-- [aggregate_digest::matrix::{aggregate_digest::matrix::KeyMatrix}::entries]:
    Source: 'aggregate/digest/src/matrix.rs' -/
def _root_.aggregate_digest.matrix.KeyMatrix.impl.entries
  (self : matrix.KeyMatrix) :
  Result (Array (Array Std.U64 256#usize) 36#usize)
  := do
  ok self.entries

/-- [aggregate_digest::matrix::{aggregate_digest::matrix::KeyMatrix}::add]: loop body 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.matrix.KeyMatrix.add_loop.body
  (other : matrix.KeyMatrix) (iter : core.ops.range.Range Std.Usize)
  (self : matrix.KeyMatrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × matrix.KeyMatrix)
    matrix.KeyMatrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize self.entries i
    let a1 ← Array.index_usize other.entries i
    let a2 ← ring.add_to a a1
    let a3 := index_mut_back a2
    ok (cont (iter1, { entries := a3 }))

/-- [aggregate_digest::matrix::{aggregate_digest::matrix::KeyMatrix}::add]: loop 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_digest.matrix.KeyMatrix.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : matrix.KeyMatrix)
  (other : matrix.KeyMatrix) :
  Result matrix.KeyMatrix
  := do
  loop
    (fun (iter1, self1) => matrix.KeyMatrix.add_loop.body other iter1 self1)
    (iter, self)

/-- [aggregate_digest::matrix::{aggregate_digest::matrix::KeyMatrix}::add]:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[reducible]
def _root_.aggregate_digest.matrix.KeyMatrix.add
  (self : matrix.KeyMatrix) (other : matrix.KeyMatrix) :
  Result matrix.KeyMatrix
  := do
  matrix.KeyMatrix.add_loop { start := 0#usize, «end» := 36#usize } self other

/-- [aggregate_digest::matrix::address]:
    Source: 'aggregate/digest/src/matrix.rs' -/
def _root_.aggregate_digest.matrix.address (pk : Slice Std.U8) : Result (Array Std.U8 8#usize) := do
  let tr ← mldsa.hash.tr pk
  let i ← Array.index_usize tr 0#usize
  let i1 ← Array.index_usize tr 1#usize
  let i2 ← Array.index_usize tr 2#usize
  let i3 ← Array.index_usize tr 3#usize
  let i4 ← Array.index_usize tr 4#usize
  let i5 ← Array.index_usize tr 5#usize
  let i6 ← Array.index_usize tr 6#usize
  let i7 ← Array.index_usize tr 7#usize
  ok (Array.make 8#usize [ i, i1, i2, i3, i4, i5, i6, i7 ])

/-- [aggregate_digest::matrix::frame]: loop body 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.matrix.frame_loop0.body
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.U8 144#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    144#usize)) (Array Std.U8 144#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let i1 ← Array.index_usize matrix.LABEL i
    let a ← Array.update y i i1
    ok (cont (iter1, a))

/-- [aggregate_digest::matrix::frame]: loop 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_digest.matrix.frame_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.U8 144#usize) :
  Result (Array Std.U8 144#usize)
  := do
  loop
    (fun (iter1, y1) => matrix.frame_loop0.body iter1 y1)
    (iter, y)

/-- [aggregate_digest::matrix::frame]: loop body 1:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.matrix.frame_loop1.body
  (j : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (y : Array Std.U8 144#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    144#usize)) (Array Std.U8 144#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← j >>> i1
    let i3 ← 128#usize + i
    let i4 ← lift (UScalar.cast .U8 i2)
    let a ← Array.update y i3 i4
    ok (cont (iter1, a))

/-- [aggregate_digest::matrix::frame]: loop 1:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_digest.matrix.frame_loop1
  (iter : core.ops.range.Range Std.Usize) (j : Std.U32)
  (y : Array Std.U8 144#usize) :
  Result (Array Std.U8 144#usize)
  := do
  loop
    (fun (iter1, y1) => matrix.frame_loop1.body j iter1 y1)
    (iter, y)

/-- [aggregate_digest::matrix::frame]: loop body 2:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.matrix.frame_loop2.body
  (address : Array Std.U8 8#usize) (iter : core.ops.range.Range Std.Usize)
  (y : Array Std.U8 144#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    144#usize)) (Array Std.U8 144#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let i1 ← Array.index_usize address i
    let i2 ← 136#usize + i
    let a ← Array.update y i2 i1
    ok (cont (iter1, a))

/-- [aggregate_digest::matrix::frame]: loop 2:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_digest.matrix.frame_loop2
  (iter : core.ops.range.Range Std.Usize) (address : Array Std.U8 8#usize)
  (y : Array Std.U8 144#usize) :
  Result (Array Std.U8 144#usize)
  := do
  loop
    (fun (iter1, y1) => matrix.frame_loop2.body address iter1 y1)
    (iter, y)

/-- [aggregate_digest::matrix::frame]:
    Source: 'aggregate/digest/src/matrix.rs' -/
def _root_.aggregate_digest.matrix.frame
  (address : Array Std.U8 8#usize) (j : Std.U32) :
  Result (Array Std.U8 144#usize)
  := do
  let y := Array.repeat 144#usize 0#u8
  let y1 ← matrix.frame_loop0 { start := 0#usize, «end» := 16#usize } y
  let y2 ← matrix.frame_loop1 { start := 0#usize, «end» := 4#usize } j y1
  let a ← Array.update y2 132#usize 1#u8
  matrix.frame_loop2 { start := 0#usize, «end» := 8#usize } address a

/-- [aggregate_digest::matrix::stream]: loop body 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.matrix.stream_loop.body
  (address : Array Std.U8 8#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U8 57936#usize) (block : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    57936#usize) × (Array Std.U8 64#usize)) (Array Std.U8 57936#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← i % 64#usize
    let block1 ←
      if i1 = 0#usize
      then
        do
        let i2 ← i / 64#usize
        let i3 ← lift (UScalar.cast .U32 i2)
        let a ← matrix.frame address i3
        let s ← lift (Array.to_slice a)
        ext.sha512 s
      else ok block
    let i2 ← i % 64#usize
    let i3 ← Array.index_usize block1 i2
    let a ← Array.update x i i3
    ok (cont (iter1, a, block1))

/-- [aggregate_digest::matrix::stream]: loop 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_digest.matrix.stream_loop
  (iter : core.ops.range.Range Std.Usize) (address : Array Std.U8 8#usize)
  (x : Array Std.U8 57936#usize) (block : Array Std.U8 64#usize) :
  Result (Array Std.U8 57936#usize)
  := do
  loop
    (fun (iter1, x1, block1) => matrix.stream_loop.body address iter1 x1
      block1)
    (iter, x, block)

/-- [aggregate_digest::matrix::stream]:
    Source: 'aggregate/digest/src/matrix.rs' -/
def _root_.aggregate_digest.matrix.stream
  (address : Array Std.U8 8#usize) : Result (Array Std.U8 57936#usize) := do
  let x := Array.repeat 57936#usize 0#u8
  let block := Array.repeat 64#usize 0#u8
  matrix.stream_loop { start := 0#usize, «end» := matrix.STREAM_BYTES } address
    x block

/-- [aggregate_digest::matrix::draw]: loop body 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.matrix.draw_loop.body
  (x : Array Std.U8 57936#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (d : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some b =>
    let i1 ← 6#usize * i
    let i2 ← i1 + b
    let i3 ← Array.index_usize x i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← 8#usize * b
    let i6 ← i4 <<< i5
    let d1 ← d + i6
    ok (cont (iter1, d1))

/-- [aggregate_digest::matrix::draw]: loop 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_digest.matrix.draw_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U8 57936#usize)
  (i : Std.Usize) (d : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, d1) => matrix.draw_loop.body x i iter1 d1)
    (iter, d)

/-- [aggregate_digest::matrix::draw]:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[reducible]
def _root_.aggregate_digest.matrix.draw
  (x : Array Std.U8 57936#usize) (i : Std.Usize) : Result Std.U64 := do
  matrix.draw_loop { start := 0#usize, «end» := 6#usize } x i 0#u64

/-- [aggregate_digest::matrix::put]: loop body 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.matrix.put_loop.body
  (i : Std.Usize) (d : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U8 57936#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    57936#usize)) (Array Std.U8 57936#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let i1 ← 8#usize * b
    let i2 ← d >>> i1
    let i3 ← 6#usize * i
    let i4 ← i3 + b
    let i5 ← lift (UScalar.cast .U8 i2)
    let a ← Array.update x i4 i5
    ok (cont (iter1, a))

/-- [aggregate_digest::matrix::put]: loop 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_digest.matrix.put_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U8 57936#usize)
  (i : Std.Usize) (d : Std.U64) :
  Result (Array Std.U8 57936#usize)
  := do
  loop
    (fun (iter1, x1) => matrix.put_loop.body i d iter1 x1)
    (iter, x)

/-- [aggregate_digest::matrix::put]:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[reducible]
def _root_.aggregate_digest.matrix.put
  (x : Array Std.U8 57936#usize) (i : Std.Usize) (d : Std.U64) :
  Result (Array Std.U8 57936#usize)
  := do
  matrix.put_loop { start := 0#usize, «end» := 6#usize } x i d

/-- [aggregate_digest::matrix::matrix_of]: loop body 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.matrix.matrix_of_loop.body
  (x : Array Std.U8 57936#usize) (iter : core.ops.range.Range Std.Usize)
  (m : matrix.KeyMatrix) (kept : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × matrix.KeyMatrix ×
    Std.Usize) (matrix.KeyMatrix × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, kept))
  | some i =>
    let i1 ← matrix.draw x i
    let i2 ← matrix.LOW
    let v ← i1 % i2
    let i3 ← ring.P
    if v < i3
    then
      if kept < matrix.VALUES
      then
        let i4 ← kept / 256#usize
        let i5 ← kept % 256#usize
        let (a, index_mut_back) ← Array.index_mut_usize m.entries i4
        let a1 ← Array.update a i5 v
        let kept1 ← kept + 1#usize
        let a2 := index_mut_back a1
        ok (cont (iter1, { entries := a2 }, kept1))
      else ok (cont (iter1, m, kept))
    else ok (cont (iter1, m, kept))

/-- [aggregate_digest::matrix::matrix_of]: loop 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_digest.matrix.matrix_of_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U8 57936#usize)
  (m : matrix.KeyMatrix) (kept : Std.Usize) :
  Result (matrix.KeyMatrix × Std.Usize)
  := do
  loop
    (fun (iter1, m1, kept1) => matrix.matrix_of_loop.body x iter1 m1 kept1)
    (iter, m, kept)

/-- [aggregate_digest::matrix::matrix_of]:
    Source: 'aggregate/digest/src/matrix.rs' -/
def _root_.aggregate_digest.matrix.matrix_of
  (x : Array Std.U8 57936#usize) : Result (Option matrix.KeyMatrix) := do
  let m ← matrix.KeyMatrix.zero
  let (m1, kept) ←
    matrix.matrix_of_loop { start := 0#usize, «end» := matrix.DRAWS } x m
      0#usize
  if kept < matrix.VALUES
  then ok none
  else ok (some m1)

/-- [aggregate_digest::matrix::overwrite]: loop body 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.matrix.overwrite_loop.body
  (m : matrix.KeyMatrix) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U8 57936#usize) (kept : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    57936#usize) × Std.Usize) (Array Std.U8 57936#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let d ← matrix.draw x i
    let i1 ← matrix.LOW
    let i2 ← d % i1
    let i3 ← ring.P
    if i2 < i3
    then
      if kept < matrix.VALUES
      then
        let i4 ← matrix.LOW
        let i5 ← d / i4
        let i6 ← matrix.LOW
        let i7 ← i5 * i6
        let i8 ← kept / 256#usize
        let i9 ← kept % 256#usize
        let a ← Array.index_usize m.entries i8
        let i10 ← Array.index_usize a i9
        let i11 ← i7 + i10
        let x1 ← matrix.put x i i11
        let kept1 ← kept + 1#usize
        ok (cont (iter1, x1, kept1))
      else ok (cont (iter1, x, kept))
    else ok (cont (iter1, x, kept))

/-- [aggregate_digest::matrix::overwrite]: loop 0:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_digest.matrix.overwrite_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U8 57936#usize)
  (m : matrix.KeyMatrix) (kept : Std.Usize) :
  Result (Array Std.U8 57936#usize)
  := do
  loop
    (fun (iter1, x1, kept1) => matrix.overwrite_loop.body m iter1 x1 kept1)
    (iter, x, kept)

/-- [aggregate_digest::matrix::overwrite]:
    Source: 'aggregate/digest/src/matrix.rs' -/
@[reducible]
def _root_.aggregate_digest.matrix.overwrite
  (x : Array Std.U8 57936#usize) (m : matrix.KeyMatrix) :
  Result (Array Std.U8 57936#usize)
  := do
  matrix.overwrite_loop { start := 0#usize, «end» := matrix.DRAWS } x m 0#usize

/-- [aggregate_digest::matrix::plant]:
    Source: 'aggregate/digest/src/matrix.rs' -/
def _root_.aggregate_digest.matrix.plant
  (x : Array Std.U8 57936#usize) (m : matrix.KeyMatrix) :
  Result (Array Std.U8 57936#usize)
  := do
  let o ← matrix.matrix_of x
  let b := core.option.Option.is_some o
  if b
  then matrix.overwrite x m
  else ok x

end aggregate_digest
