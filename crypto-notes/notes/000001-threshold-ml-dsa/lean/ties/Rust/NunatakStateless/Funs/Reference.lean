-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.Keys
import Rust.NunatakStateless.Funs.Params
import Rust.NunatakStateless.Funs.Pieces
import Rust.NunatakStateless.Funs.Sign
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::reference::{impl core::ops::drop::Drop for nunatak_stateless::reference::Whole}::drop]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.Whole.Insts.CoreOpsDropDrop.drop
  (self : reference.Whole) : Result reference.Whole := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.s
  ok { self with seeds := a, s := v }

/-- Trait implementation: [nunatak_stateless::reference::{impl core::ops::drop::Drop for nunatak_stateless::reference::Whole}]
    Source: 'nunatak-stateless/src/reference.rs' -/
@[reducible]
def _root_.nunatak_stateless.reference.Whole.Insts.CoreOpsDropDrop : core.ops.drop.Drop reference.Whole
  := {
  drop := reference.Whole.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::reference::gather]: loop body 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.gather_loop0.body
  (keys1 : Array keys.Keys 4#usize) (iter : core.ops.range.Range Std.Usize)
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some j =>
    let i ← j + 1#usize
    let i1 ← i % params.PARTIES
    let k ← Array.index_usize keys1 i1
    let v ← Array.index_usize k.pieces j
    let i2 := alloc.vec.Vec.len v
    let i3 ← keys.PIECE_LEN
    if i2 != i3
    then ok (cont (iter1, false))
    else ok (cont (iter1, fits))

/-- [nunatak_stateless::reference::gather]: loop 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.gather_loop0
  (iter : core.ops.range.Range Std.Usize) (keys1 : Array keys.Keys 4#usize)
  (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => reference.gather_loop0.body keys1 iter1 fits1)
    (iter, fits)

/-- [nunatak_stateless::reference::gather]: loop body 2:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.gather_loop1_loop0.body
  (j : Std.Usize) (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let v1 ← Array.index_usize a j
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i
    let v2 := index_mut_back i3
    ok (cont (iter1, v2))

/-- [nunatak_stateless::reference::gather]: loop 2:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.gather_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (j : Std.Usize) (a : Array (alloc.vec.Vec Std.U32) 4#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => reference.gather_loop1_loop0.body j a iter1 v1)
    (iter, v)

/-- [nunatak_stateless::reference::gather]: loop body 1:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.gather_loop1.body
  (keys1 : Array keys.Keys 4#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U8 32#usize) 4#usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize) × (alloc.vec.Vec Std.U32)) ((Array (Array Std.U8
    32#usize) 4#usize) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, v))
  | some j =>
    let i ← j + 1#usize
    let i1 ← i % params.PARTIES
    let holder ← Array.index_usize keys1 i1
    let a1 ← Array.index_usize holder.seeds j
    let a2 ← Array.update a j a1
    let i2 ← keys.PIECE_LEN
    let v1 ←
      reference.gather_loop1_loop0 { start := 0#usize, «end» := i2 } v j
        holder.pieces
    ok (cont (iter1, a2, v1))

/-- [nunatak_stateless::reference::gather]: loop 1:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.gather_loop1
  (iter : core.ops.range.Range Std.Usize) (keys1 : Array keys.Keys 4#usize)
  (a : Array (Array Std.U8 32#usize) 4#usize) (v : alloc.vec.Vec Std.U32) :
  Result ((Array (Array Std.U8 32#usize) 4#usize) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, a1, v1) => reference.gather_loop1.body keys1 iter1 a1 v1)
    (iter, a, v)

/-- [nunatak_stateless::reference::gather]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.gather
  (keys1 : Array keys.Keys 4#usize) : Result (Option reference.Whole) := do
  let fits ←
    reference.gather_loop0 { start := 0#usize, «end» := params.PARTIES } keys1
      true
  if fits
  then
    let a := Array.repeat 32#usize 0#u8
    let a1 := Array.repeat 4#usize a
    let i ← keys.PIECE_LEN
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    let k ← Array.index_usize keys1 0#usize
    let (a2, v1) ←
      reference.gather_loop1 { start := 0#usize, «end» := params.PARTIES }
        keys1 a1 v
    ok (some { seeds := a2, s := v1, kd := k.kd })
  else ok none

/-- [nunatak_stateless::reference::{impl core::ops::drop::Drop for nunatak_stateless::reference::NonceSum}::drop]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.NonceSum.Insts.CoreOpsDropDrop.drop
  (self : reference.NonceSum) : Result reference.NonceSum := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.xi
  ok { self with xi := v }

/-- Trait implementation: [nunatak_stateless::reference::{impl core::ops::drop::Drop for nunatak_stateless::reference::NonceSum}]
    Source: 'nunatak-stateless/src/reference.rs' -/
@[reducible]
def _root_.nunatak_stateless.reference.NonceSum.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  reference.NonceSum := {
  drop := reference.NonceSum.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::reference::nonce_rounding]: loop body 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.nonce_rounding_loop.body
  (x : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize x j
    let i1 ← pieces.index i 17#usize
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [nunatak_stateless::reference::nonce_rounding]: loop 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.nonce_rounding_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 4#usize)
  (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => reference.nonce_rounding_loop.body x iter1 sum1)
    (iter, sum)

/-- [nunatak_stateless::reference::nonce_rounding]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.nonce_rounding (x : Array Std.U64 4#usize) : Result Std.U8 := do
  let sum ←
    reference.nonce_rounding_loop { start := 0#usize, «end» := params.PARTIES }
      x 1#u32
  let i ← sum >>> 17#i32
  let i1 ← lift (i &&& 7#u32)
  ok (UScalar.cast .U8 i1)

/-- [nunatak_stateless::reference::nonce]: loop body 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.nonce_loop0.body
  (pieces1 : Array pieces.Nonce 4#usize)
  (iter : core.ops.range.Range Std.Usize) (g : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let n ← Array.index_usize pieces1 0#usize
    let i1 ← pieces.Nonce.x n i
    let n1 ← Array.index_usize pieces1 1#usize
    let i2 ← pieces.Nonce.x n1 i
    let n2 ← Array.index_usize pieces1 2#usize
    let i3 ← pieces.Nonce.x n2 i
    let n3 ← Array.index_usize pieces1 3#usize
    let i4 ← pieces.Nonce.x n3 i
    let i5 ← reference.nonce_rounding (Array.make 4#usize [ i1, i2, i3, i4 ])
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) g
        i
    let g1 := index_mut_back i5
    ok (cont (iter1, g1))

/-- [nunatak_stateless::reference::nonce]: loop 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.nonce_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pieces1 : Array pieces.Nonce 4#usize) (g : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, g1) => reference.nonce_loop0.body pieces1 iter1 g1)
    (iter, g)

/-- [nunatak_stateless::reference::nonce]: loop body 2:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.nonce_loop1_loop0.body
  (part : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (xi : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xi)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) xi i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) part
        i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        xi i
    let xi1 := index_mut_back i3
    ok (cont (iter1, xi1))

/-- [nunatak_stateless::reference::nonce]: loop 2:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.nonce_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (xi : alloc.vec.Vec Std.U32)
  (part : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, xi1) => reference.nonce_loop1_loop0.body part iter1 xi1)
    (iter, xi)

/-- [nunatak_stateless::reference::nonce]: loop body 1:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.nonce_loop1.body
  (pieces1 : Array pieces.Nonce 4#usize)
  (iter : core.ops.range.Range Std.Usize) (xi : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xi)
  | some j =>
    let n ← Array.index_usize pieces1 j
    let part ← pieces.Nonce.xi n
    let xi1 ←
      reference.nonce_loop1_loop0
        { start := 0#usize, «end» := params.NONCE_LEN } xi part
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) part
    ok (cont (iter1, xi1))

/-- [nunatak_stateless::reference::nonce]: loop 1:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.nonce_loop1
  (iter : core.ops.range.Range Std.Usize)
  (pieces1 : Array pieces.Nonce 4#usize) (xi : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, xi1) => reference.nonce_loop1.body pieces1 iter1 xi1)
    (iter, xi)

/-- [nunatak_stateless::reference::nonce]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.nonce
  (key : keys.Keys) (whole : reference.Whole) (mu : Array Std.U8 64#usize)
  (nu : Std.U32) :
  Result reference.NonceSum
  := do
  let a ← Array.index_usize whole.seeds 0#usize
  let n ← pieces.Nonce.expand a whole.kd mu nu
  let a1 ← Array.index_usize whole.seeds 1#usize
  let n1 ← pieces.Nonce.expand a1 whole.kd mu nu
  let a2 ← Array.index_usize whole.seeds 2#usize
  let n2 ← pieces.Nonce.expand a2 whole.kd mu nu
  let a3 ← Array.index_usize whole.seeds 3#usize
  let n3 ← pieces.Nonce.expand a3 whole.kd mu nu
  let g ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.NONCE_LEN
  let xi ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let g1 ←
    reference.nonce_loop0 { start := 0#usize, «end» := params.NONCE_LEN }
      (Array.make 4#usize [ n, n1, n2, n3 ]) g
  let xi1 ←
    reference.nonce_loop1 { start := 0#usize, «end» := params.PARTIES }
      (Array.make 4#usize [ n, n1, n2, n3 ]) xi
  let s := alloc.vec.Vec.deref g1
  let shift ← pieces.shift key.public.a s
  ok
    {
      pieces := (Array.make 4#usize [ n, n1, n2, n3 ]),
      g := g1,
      xi := xi1,
      shift
    }

/-- [nunatak_stateless::reference::commit_rounding]: loop body 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.commit_rounding_loop.body
  (x : Array Std.U64 5#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize x j
    let i1 ← pieces.index i 15#usize
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [nunatak_stateless::reference::commit_rounding]: loop 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.commit_rounding_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 5#usize)
  (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => reference.commit_rounding_loop.body x iter1 sum1)
    (iter, sum)

/-- [nunatak_stateless::reference::commit_rounding]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.commit_rounding (x : Array Std.U64 5#usize) : Result Std.U8 := do
  let sum ←
    reference.commit_rounding_loop { start := 0#usize, «end» := 5#usize } x
      2#u32
  let i ← sum >>> 15#i32
  let i1 ← lift (i &&& 15#u32)
  ok (UScalar.cast .U8 i1)

/-- [nunatak_stateless::reference::{impl core::ops::drop::Drop for nunatak_stateless::reference::Attempt}::drop]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.Attempt.Insts.CoreOpsDropDrop.drop
  (self : reference.Attempt) : Result reference.Attempt := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.cs1
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.psi2
  ok { self with cs1 := v, psi2 := v1 }

/-- Trait implementation: [nunatak_stateless::reference::{impl core::ops::drop::Drop for nunatak_stateless::reference::Attempt}]
    Source: 'nunatak-stateless/src/reference.rs' -/
@[reducible]
def _root_.nunatak_stateless.reference.Attempt.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  reference.Attempt := {
  drop := reference.Attempt.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::reference::attempt]: loop body 1:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.attempt_loop0_loop0.body
  (x : Array (alloc.vec.Vec Std.U64) 5#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (xi2 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xi2)
  | some j =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) xi2 i
    let v ← Array.index_usize x j
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i3 ← mldsa.ring.reduce i2
    let i4 ← mldsa.ring.add i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        xi2 i
    let xi21 := index_mut_back i4
    ok (cont (iter1, xi21))

/-- [nunatak_stateless::reference::attempt]: loop 1:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.attempt_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (alloc.vec.Vec Std.U64) 5#usize) (xi2 : alloc.vec.Vec Std.U32)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, xi21) => reference.attempt_loop0_loop0.body x i iter1 xi21)
    (iter, xi2)

/-- [nunatak_stateless::reference::attempt]: loop body 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.attempt_loop0.body
  (x : Array (alloc.vec.Vec Std.U64) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (w1 : alloc.vec.Vec Std.U8)
  (xi2 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w1, xi2))
  | some i =>
    let v ← Array.index_usize x 0#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let v1 ← Array.index_usize x 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i
    let v2 ← Array.index_usize x 2#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2 i
    let v3 ← Array.index_usize x 3#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v3 i
    let v4 ← Array.index_usize x 4#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v4 i
    let i6 ←
      reference.commit_rounding (Array.make 5#usize [ i1, i2, i3, i4, i5 ])
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) w1
        i
    let w11 := index_mut_back i6
    let xi21 ←
      reference.attempt_loop0_loop0 { start := 0#usize, «end» := 5#usize } x
        xi2 i
    ok (cont (iter1, w11, xi21))

/-- [nunatak_stateless::reference::attempt]: loop 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.attempt_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (alloc.vec.Vec Std.U64) 5#usize) (w1 : alloc.vec.Vec Std.U8)
  (xi2 : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, w11, xi21) => reference.attempt_loop0.body x iter1 w11 xi21)
    (iter, w1, xi2)

/-- [nunatak_stateless::reference::attempt]: loop body 2:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.attempt_loop1.body
  (xi2 : alloc.vec.Vec Std.U32) (cs2 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (psi2 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done psi2)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) xi2 i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) cs2 i
    let i3 ← mldsa.ring.mul 16#u32 i2
    let i4 ← mldsa.ring.sub i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        psi2 i
    let psi21 := index_mut_back i4
    ok (cont (iter1, psi21))

/-- [nunatak_stateless::reference::attempt]: loop 2:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.attempt_loop1
  (iter : core.ops.range.Range Std.Usize) (xi2 : alloc.vec.Vec Std.U32)
  (cs2 : alloc.vec.Vec Std.U32) (psi2 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, psi21) => reference.attempt_loop1.body xi2 cs2 iter1 psi21)
    (iter, psi2)

/-- [nunatak_stateless::reference::attempt]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.attempt
  (key : keys.Keys) (whole : reference.Whole) (mu : Array Std.U8 64#usize)
  (n : reference.NonceSum) (nu : Std.U32) (a : Std.U32) :
  Result reference.Attempt
  := do
  let a1 ← Array.index_usize whole.seeds 0#usize
  let m ← pieces.Masks.expand a1 whole.kd mu nu a
  let a2 ← Array.index_usize whole.seeds 1#usize
  let m1 ← pieces.Masks.expand a2 whole.kd mu nu a
  let a3 ← Array.index_usize whole.seeds 2#usize
  let m2 ← pieces.Masks.expand a3 whole.kd mu nu a
  let a4 ← Array.index_usize whole.seeds 3#usize
  let m3 ← pieces.Masks.expand a4 whole.kd mu nu a
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 n.shift
  let n1 ← Array.index_usize n.pieces 0#usize
  let m4 ← Array.index_usize (Array.make 4#usize [ m, m1, m2, m3 ]) 0#usize
  let v1 ← pieces.commit_piece key.public.a n1 m4
  let n2 ← Array.index_usize n.pieces 1#usize
  let m5 ← Array.index_usize (Array.make 4#usize [ m, m1, m2, m3 ]) 1#usize
  let v2 ← pieces.commit_piece key.public.a n2 m5
  let n3 ← Array.index_usize n.pieces 2#usize
  let m6 ← Array.index_usize (Array.make 4#usize [ m, m1, m2, m3 ]) 2#usize
  let v3 ← pieces.commit_piece key.public.a n3 m6
  let n4 ← Array.index_usize n.pieces 3#usize
  let m7 ← Array.index_usize (Array.make 4#usize [ m, m1, m2, m3 ]) 3#usize
  let v4 ← pieces.commit_piece key.public.a n4 m7
  let w1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.COMMIT_LEN
  let xi2 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let (w11, xi21) ←
    reference.attempt_loop0 { start := 0#usize, «end» := params.COMMIT_LEN }
      (Array.make 5#usize [ v, v1, v2, v3, v4 ]) w1 xi2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 5#usize [ v, v1, v2, v3, v4 ])
  let s := alloc.vec.Vec.deref w11
  let (c_tilde, c) ← sign.challenge mu s
  let s1 := alloc.vec.Vec.deref whole.s
  let (cs1, cs2) ← sign.times_c c s1
  let psi2 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let psi21 ←
    reference.attempt_loop1 { start := 0#usize, «end» := params.COMMIT_LEN }
      xi21 cs2 psi2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) cs2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) xi21
  let s2 := alloc.vec.Vec.deref psi21
  let s3 := alloc.vec.Vec.deref w11
  let s4 := alloc.vec.Vec.deref key.t0
  let v5 ← sign.ct0 c s4
  let s5 := alloc.vec.Vec.deref v5
  let low ← sign.low_test s2 s3 s5
  ok
    {
      masks := (Array.make 4#usize [ m, m1, m2, m3 ]),
      w1 := w11,
      c_tilde,
      c,
      cs1,
      psi2 := psi21,
      low
    }

/-- [nunatak_stateless::reference::signed]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.signed
  (key : keys.Keys) («at» : reference.Attempt)
  (z : Option (alloc.vec.Vec Std.I32)) (a : Std.U32) :
  Result reference.Outcome
  := do
  match z with
  | none => ok reference.Outcome.Broken
  | some z1 =>
    let s := alloc.vec.Vec.deref «at».c_tilde
    let s1 := alloc.vec.Vec.deref z1
    let s2 := alloc.vec.Vec.deref «at».w1
    let o ← sign.signature key.public s «at».c s1 s2
    match o with
    | none => ok reference.Outcome.Broken
    | some sig => ok (reference.Outcome.Signs sig a)

/-- [nunatak_stateless::reference::finish]: loop body 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.finish_loop0.body
  (n : reference.NonceSum) («at» : reference.Attempt)
  (iter : core.ops.range.Range Std.Usize) (psi : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (reference.NonceSum × reference.Attempt × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (n, «at», psi))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) 
        n.xi i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        «at».cs1 i
    let i3 ← mldsa.ring.mul 8#u32 i2
    let i4 ← mldsa.ring.add i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        psi i
    let psi1 := index_mut_back i4
    ok (cont (iter1, psi1))

/-- [nunatak_stateless::reference::finish]: loop 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (n : reference.NonceSum)
  («at» : reference.Attempt) (psi : alloc.vec.Vec Std.U32) :
  Result (reference.NonceSum × reference.Attempt × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, psi1) => reference.finish_loop0.body n «at» iter1 psi1)
    (iter, psi)

/-- [nunatak_stateless::reference::finish]: loop body 2:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.finish_loop1_loop0.body
  (n : reference.NonceSum) («at» : reference.Attempt) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dithers : alloc.vec.Vec Std.U32)
  (masks : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.I32)) (reference.NonceSum × reference.Attempt
    × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (n, «at», dithers, masks))
  | some i =>
    let n1 ← Array.index_usize n.pieces j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        n1.dither i
    let i2 ← lift (UScalar.cast .U32 i1)
    let dithers1 ← alloc.vec.Vec.push dithers i2
    let m ← Array.index_usize «at».masks j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
        m.mask i
    let masks1 ← alloc.vec.Vec.push masks i3
    ok (cont (iter1, dithers1, masks1))

/-- [nunatak_stateless::reference::finish]: loop 2:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.finish_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (n : reference.NonceSum)
  («at» : reference.Attempt) (dithers : alloc.vec.Vec Std.U32)
  (masks : alloc.vec.Vec Std.I32) (j : Std.Usize) :
  Result (reference.NonceSum × reference.Attempt × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, dithers1, masks1) => reference.finish_loop1_loop0.body n «at»
      j iter1 dithers1 masks1)
    (iter, dithers, masks)

/-- [nunatak_stateless::reference::finish]: loop body 1:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.finish_loop1.body
  (iter : core.ops.range.Range Std.Usize) (n : reference.NonceSum)
  («at» : reference.Attempt) (dithers : alloc.vec.Vec Std.U32)
  (masks : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × reference.NonceSum ×
    reference.Attempt × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.I32))
    (reference.NonceSum × reference.Attempt × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (n, «at», dithers, masks))
  | some j =>
    let (n1, at1, dithers1, masks1) ←
      reference.finish_loop1_loop0
        { start := 0#usize, «end» := params.NONCE_LEN } n «at» dithers masks j
    ok (cont (iter1, n1, at1, dithers1, masks1))

/-- [nunatak_stateless::reference::finish]: loop 1:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.finish_loop1
  (iter : core.ops.range.Range Std.Usize) (n : reference.NonceSum)
  («at» : reference.Attempt) (dithers : alloc.vec.Vec Std.U32)
  (masks : alloc.vec.Vec Std.I32) :
  Result (reference.NonceSum × reference.Attempt × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, n1, at1, dithers1, masks1) => reference.finish_loop1.body
      iter1 n1 at1 dithers1 masks1)
    (iter, n, «at», dithers, masks)

/-- [nunatak_stateless::reference::finish]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.finish
  (key : keys.Keys) (n : reference.NonceSum) («at» : reference.Attempt)
  (a : Std.U32) :
  Result reference.Outcome
  := do
  let psi ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let (n1, at1, psi1) ←
    reference.finish_loop0 { start := 0#usize, «end» := params.NONCE_LEN } n
      «at» psi
  let s := alloc.vec.Vec.deref psi1
  let o ← sign.high_test s
  let b := core.option.Option.is_some o
  if b
  then
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) psi1
    ok reference.Outcome.Fails
  else
    let i ← params.PARTIES * params.NONCE_LEN
    let dithers := alloc.vec.Vec.with_capacity Std.U32 i
    let i1 ← params.PARTIES * params.NONCE_LEN
    let masks := alloc.vec.Vec.with_capacity Std.I32 i1
    let (n2, at2, dithers1, masks1) ←
      reference.finish_loop1 { start := 0#usize, «end» := params.PARTIES } n1
        at1 dithers masks
    let s1 := alloc.vec.Vec.deref psi1
    let s2 := alloc.vec.Vec.deref n2.g
    let s3 := alloc.vec.Vec.deref dithers1
    let s4 := alloc.vec.Vec.deref masks1
    let z ← sign.response s1 s2 s3 s4
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) psi1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) dithers1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes) masks1
    reference.signed key at2 z a

/-- [nunatak_stateless::reference::try_nonce]: loop body 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.try_nonce_loop.body
  (key : keys.Keys) (whole : reference.Whole) (mu : Array Std.U8 64#usize)
  (nu : Std.U32) (n : reference.NonceSum) (outcome : reference.Outcome)
  (searching : Bool) (a : Std.U32) :
  Result (ControlFlow (reference.Outcome × Bool × Std.U32) reference.Outcome)
  := do
  if searching
  then
    if a < params.LIMIT
    then
      let «at» ← reference.attempt key whole mu n nu a
      let b ← sign.Low.Insts.CoreCmpPartialEqLow.eq «at».low sign.Low.Pass
      let (outcome1, searching1) ←
        if b
        then
          do
          let outcome2 ← reference.finish key n «at» a
          ok (outcome2, false)
        else ok (outcome, true)
      let a1 ← a + 1#u32
      ok (cont (outcome1, searching1, a1))
    else ok (done outcome)
  else ok (done outcome)

/-- [nunatak_stateless::reference::try_nonce]: loop 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.try_nonce_loop
  (key : keys.Keys) (whole : reference.Whole) (mu : Array Std.U8 64#usize)
  (nu : Std.U32) (n : reference.NonceSum) (outcome : reference.Outcome)
  (searching : Bool) (a : Std.U32) :
  Result reference.Outcome
  := do
  loop
    (fun (outcome1, searching1, a1) => reference.try_nonce_loop.body key whole
      mu nu n outcome1 searching1 a1)
    (outcome, searching, a)

/-- [nunatak_stateless::reference::try_nonce]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.try_nonce
  (key : keys.Keys) (whole : reference.Whole) (mu : Array Std.U8 64#usize)
  (nu : Std.U32) :
  Result reference.Outcome
  := do
  let n ← reference.nonce key whole mu nu
  reference.try_nonce_loop key whole mu nu n reference.Outcome.Fails true 0#u32

/-- [nunatak_stateless::reference::sign_in_clear]: loop body 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.reference.sign_in_clear_loop.body
  (whole : reference.Whole) (key : keys.Keys) (mu : Array Std.U8 64#usize)
  (result : Option ((alloc.vec.Vec Std.U8) × Std.U32 × Std.U32)) (going : Bool)
  (nu : Std.U32) :
  Result (ControlFlow ((Option ((alloc.vec.Vec Std.U8) × Std.U32 × Std.U32)) ×
    Bool × Std.U32) (Option ((alloc.vec.Vec Std.U8) × Std.U32 × Std.U32)))
  := do
  if going
  then
    if nu < params.LIMIT
    then
      let o ← reference.try_nonce key whole mu nu
      let (result1, going1) ←
        match o with
        | reference.Outcome.Fails => ok (result, true)
        | reference.Outcome.Signs sig a => ok (some (sig, nu, a), false)
        | reference.Outcome.Broken => ok (result, false)
      let nu1 ← nu + 1#u32
      ok (cont (result1, going1, nu1))
    else ok (done result)
  else ok (done result)

/-- [nunatak_stateless::reference::sign_in_clear]: loop 0:
    Source: 'nunatak-stateless/src/reference.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.reference.sign_in_clear_loop
  (whole : reference.Whole) (key : keys.Keys) (mu : Array Std.U8 64#usize)
  (result : Option ((alloc.vec.Vec Std.U8) × Std.U32 × Std.U32)) (going : Bool)
  (nu : Std.U32) :
  Result (Option ((alloc.vec.Vec Std.U8) × Std.U32 × Std.U32))
  := do
  loop
    (fun (result1, going1, nu1) => reference.sign_in_clear_loop.body whole key
      mu result1 going1 nu1)
    (result, going, nu)

/-- [nunatak_stateless::reference::sign_in_clear]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.sign_in_clear
  (keys1 : Array keys.Keys 4#usize) (formatted : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Std.U8) × Std.U32 × Std.U32))
  := do
  let o ← reference.gather keys1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let key ← Array.index_usize keys1 0#usize
    let a ← keys.Keys.tr key
    let mu ← sign.mu a formatted
    reference.sign_in_clear_loop val key mu none true 0#u32
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × Std.U32 × Std.U32) residual

/-- [nunatak_stateless::reference::rounding_in_clear]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.rounding_in_clear
  (keys1 : Array keys.Keys 4#usize) (formatted : Slice Std.U8) (nu : Std.U32) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← reference.gather keys1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let k ← Array.index_usize keys1 0#usize
    let a ← keys.Keys.tr k
    let mu ← sign.mu a formatted
    let k1 ← Array.index_usize keys1 0#usize
    let ns ← reference.nonce k1 val mu nu
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 ns.g
    ok (some v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [nunatak_stateless::reference::verdict_in_clear]:
    Source: 'nunatak-stateless/src/reference.rs' -/
def _root_.nunatak_stateless.reference.verdict_in_clear
  (keys1 : Array keys.Keys 4#usize) (formatted : Slice Std.U8) (nu : Std.U32)
  (a : Std.U32) :
  Result (Option (Bool × Bool))
  := do
  let o ← reference.gather keys1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let key ← Array.index_usize keys1 0#usize
    let a1 ← keys.Keys.tr key
    let mu ← sign.mu a1 formatted
    let n ← reference.nonce key val mu nu
    let «at» ← reference.attempt key val mu n nu a
    let b ←
      core.cmp.PartialEq.ne.trait_default sign.Low.Insts.CoreCmpPartialEqLow
        «at».low sign.Low.Pass
    if b
    then ok (some (false, false))
    else
      let o1 ← reference.finish key n «at» a
      match o1 with
      | reference.Outcome.Fails => ok (some (true, false))
      | reference.Outcome.Signs _ _ => ok (some (true, true))
      | reference.Outcome.Broken => ok (some (true, false))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Bool × Bool) residual

end nunatak_stateless
