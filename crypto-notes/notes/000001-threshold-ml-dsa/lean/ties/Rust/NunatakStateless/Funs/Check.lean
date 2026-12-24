-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.Code
import Rust.NunatakStateless.Funs.Lib
import Rust.NunatakStateless.Funs.Link
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::check::COIN_BYTES]
    Source: 'nunatak-stateless/src/check.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.check.COIN_BYTES : Std.Usize := 32#usize

/-- [nunatak_stateless::check::COINS]
    Source: 'nunatak-stateless/src/check.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.check.COINS : Result Std.Usize := nunatak.params.LEVELS + 1#usize

/-- [nunatak_stateless::check::FIRST_COIN_BYTES]
    Source: 'nunatak-stateless/src/check.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.check.FIRST_COIN_BYTES : Std.Usize := 64#usize

/-- [nunatak_stateless::check::COINS_LEN]
    Source: 'nunatak-stateless/src/check.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.check.COINS_LEN : Result Std.Usize := do
  let i ← check.COINS
  let i1 ← i - 1#usize
  let i2 ← i1 * check.COIN_BYTES
  check.FIRST_COIN_BYTES + i2

/-- [nunatak_stateless::check::FIELD_BYTES]
    Source: 'nunatak-stateless/src/check.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.check.FIELD_BYTES : Std.Usize := 32#usize

/-- [nunatak_stateless::check::CHAIN_ROOM]
    Source: 'nunatak-stateless/src/check.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.check.CHAIN_ROOM : Std.Usize := 104#usize

/-- [nunatak_stateless::check::{impl core::ops::drop::Drop for nunatak_stateless::check::Lanes}::drop]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.Lanes.Insts.CoreOpsDropDrop.drop
  (self : check.Lanes) : Result check.Lanes := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.factors
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.linear
  ok { self with factors := v, linear := v1 }

/-- Trait implementation: [nunatak_stateless::check::{impl core::ops::drop::Drop for nunatak_stateless::check::Lanes}]
    Source: 'nunatak-stateless/src/check.rs' -/
@[reducible]
def _root_.nunatak_stateless.check.Lanes.Insts.CoreOpsDropDrop : core.ops.drop.Drop check.Lanes := {
  drop := check.Lanes.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::check::lanes]: loop body 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.lanes_loop0.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some _ =>
    let s := alloc.vec.Vec.deref v
    let products1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 products s
    ok (cont (iter1, products1))

/-- [nunatak_stateless::check::lanes]: loop 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (products : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, products1) => check.lanes_loop0.body v iter1 products1)
    (iter, products)

/-- [nunatak_stateless::check::lanes]: loop body 3:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.lanes_loop1_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (w : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (factors : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some f =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v f
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 w
    let i1 ← i >>> b
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← lift (UScalar.cast .U8 i2)
    let factors1 ← alloc.vec.Vec.push factors i3
    ok (cont (iter1, factors1))

/-- [nunatak_stateless::check::lanes]: loop 3:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.lanes_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (factors : alloc.vec.Vec Std.U8)
  (w : Std.Usize) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, factors1) => check.lanes_loop1_loop0_loop0.body v w b iter1
      factors1)
    (iter, factors)

/-- [nunatak_stateless::check::lanes]: loop body 4:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.lanes_loop1_loop0_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (w : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (linear : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done linear)
  | some j =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v j
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 w
    let i1 ← i >>> b
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← lift (UScalar.cast .U8 i2)
    let linear1 ← alloc.vec.Vec.push linear i3
    ok (cont (iter1, linear1))

/-- [nunatak_stateless::check::lanes]: loop 4:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.lanes_loop1_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (linear : alloc.vec.Vec Std.U8)
  (w : Std.Usize) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, linear1) => check.lanes_loop1_loop0_loop1.body v w b iter1
      linear1)
    (iter, linear)

/-- [nunatak_stateless::check::lanes]: loop body 2:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.lanes_loop1_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (factors : alloc.vec.Vec Std.U8)
  (linear : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (factors, linear))
  | some t =>
    let i ← nunatak.params.LANES * t
    let c ← x + i
    let w ← c / 64#usize
    let b ← c % 64#usize
    let i1 := alloc.vec.Vec.len v
    let factors1 ←
      check.lanes_loop1_loop0_loop0 { start := 0#usize, «end» := i1 } v factors
        w b
    let i2 := alloc.vec.Vec.len v1
    let linear1 ←
      check.lanes_loop1_loop0_loop1 { start := 0#usize, «end» := i2 } v1 linear
        w b
    ok (cont (iter1, factors1, linear1))

/-- [nunatak_stateless::check::lanes]: loop 2:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.lanes_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (factors : alloc.vec.Vec Std.U8)
  (linear : alloc.vec.Vec Std.U8) (x : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, factors1, linear1) => check.lanes_loop1_loop0.body v v1 x
      iter1 factors1 linear1)
    (iter, factors, linear)

/-- [nunatak_stateless::check::lanes]: loop body 1:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.lanes_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (per_lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (factors : alloc.vec.Vec Std.U8)
  (linear : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (factors, linear))
  | some x =>
    let (factors1, linear1) ←
      check.lanes_loop1_loop0 { start := 0#usize, «end» := per_lane } v v1
        factors linear x
    ok (cont (iter1, factors1, linear1))

/-- [nunatak_stateless::check::lanes]: loop 1:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.lanes_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (per_lane : Std.Usize)
  (factors : alloc.vec.Vec Std.U8) (linear : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, factors1, linear1) => check.lanes_loop1.body v v1 per_lane
      iter1 factors1 linear1)
    (iter, factors, linear)

/-- [nunatak_stateless::check::lanes]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.lanes
  (rel : adder.Rel) (words : Std.Usize) : Result check.Lanes := do
  let i ← 64#usize * words
  let per_lane ← i / nunatak.params.LANES
  let i1 := alloc.vec.Vec.len rel.products
  let i2 ← per_lane * i1
  let products := alloc.vec.Vec.with_capacity Std.U32 i2
  let products1 ←
    check.lanes_loop0 { start := 0#usize, «end» := per_lane } rel.products
      products
  let i3 ← 64#usize * words
  let i4 := alloc.vec.Vec.len rel.factors
  let i5 ← i3 * i4
  let factors := alloc.vec.Vec.with_capacity Std.U8 i5
  let i6 ← 64#usize * words
  let i7 := alloc.vec.Vec.len rel.linear
  let i8 ← i6 * i7
  let linear := alloc.vec.Vec.with_capacity Std.U8 i8
  let (factors1, linear1) ←
    check.lanes_loop1 { start := 0#usize, «end» := nunatak.params.LANES }
      rel.factors rel.linear per_lane factors linear
  ok
    {
      shape := { products := products1 },
      factors := factors1,
      linear := linear1
    }

/-- [nunatak_stateless::check::{impl core::ops::drop::Drop for nunatak_stateless::check::Chain}::drop]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.Chain.Insts.CoreOpsDropDrop.drop
  (self : check.Chain) : Result check.Chain := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.salt
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.prover_view
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.state
  ok { salt := a, prover_view := a1, state := a2 }

/-- Trait implementation: [nunatak_stateless::check::{impl core::ops::drop::Drop for nunatak_stateless::check::Chain}]
    Source: 'nunatak-stateless/src/check.rs' -/
@[reducible]
def _root_.nunatak_stateless.check.Chain.Insts.CoreOpsDropDrop : core.ops.drop.Drop check.Chain := {
  drop := check.Chain.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::check::{nunatak_stateless::check::Chain}::new]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.Chain.new
  (salt : Array Std.U8 32#usize) (prover_view : Array Std.U8 64#usize) :
  Result check.Chain
  := do
  let v := alloc.vec.Vec.with_capacity Std.U8 check.CHAIN_ROOM
  let s ← lift (Array.to_slice salt)
  let v1 ← code.fixed v s
  let s1 ← lift (Array.to_slice prover_view)
  let v2 ← code.fixed v1 s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        99#u8, 111#u8, 105#u8, 110#u8, 115#u8, 45#u8, 115#u8, 116#u8, 97#u8,
        114#u8, 116#u8
        ]))
  let s3 := alloc.vec.Vec.deref v2
  let state ← oracle.view s2 s3
  ok { salt, prover_view, state }

/-- [nunatak_stateless::check::{nunatak_stateless::check::Chain}::coin]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.Chain.coin
  (self : check.Chain) (level : Std.Usize) :
  Result (nunatak.proof.Coin nunatak.field.Gf256)
  := do
  if level = 0#usize
  then ok (nunatak.proof.Coin.Oracle self.prover_view self.state)
  else
    let a ← oracle.coin_point self.state
    let s ← lift (Array.to_slice a)
    let o ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes s
    let g ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.zero
    let g1 ← lift (core.option.Option.unwrap_or o g)
    ok (nunatak.proof.Coin.Point g1)

/-- [nunatak_stateless::check::{nunatak_stateless::check::Chain}::absorb]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.Chain.absorb
  (self : check.Chain) (message : Slice Std.U8) : Result check.Chain := do
  let i := Slice.len message
  let i1 ← check.CHAIN_ROOM + i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let s ← lift (Array.to_slice self.salt)
  let v1 ← code.fixed v s
  let s1 ← lift (Array.to_slice self.state)
  let v2 ← code.fixed v1 s1
  let v3 ← code.string v2 message
  let s2 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 99#u8, 111#u8, 105#u8, 110#u8, 115#u8 ]))
  let s3 := alloc.vec.Vec.deref v3
  let a ← oracle.view s2 s3
  ok { self with state := a }

/-- [nunatak_stateless::check::coin_bytes]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.coin_bytes
  (coin : nunatak.proof.Coin nunatak.field.Gf256) : Result wiped.Bytes := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 check.COIN_BYTES
  match coin with
  | nunatak.proof.Coin.Weights seed =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← lift (Array.to_slice seed)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v1 := deref_mut_back s2
    ok v1
  | nunatak.proof.Coin.Oracle _ first =>
    let s ← lift (Array.to_slice first)
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok v1
  | nunatak.proof.Coin.Point p =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes p s
    let v1 := deref_mut_back s1
    ok v1

/-- [nunatak_stateless::check::coin_of]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.coin_of
  (bytes1 : Slice Std.U8) (level : Std.Usize)
  (prover_view : Array Std.U8 64#usize) :
  Result (core.result.Result (nunatak.proof.Coin nunatak.field.Gf256) Abort)
  := do
  if level = 0#usize
  then
    let i := Slice.len bytes1
    if i != check.FIRST_COIN_BYTES
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let first := Array.repeat 64#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut first)
      let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes1
      let first1 := to_slice_mut_back s1
      ok (core.result.Result.Ok (nunatak.proof.Coin.Oracle prover_view first1))
  else
    let i := Slice.len bytes1
    if i != check.COIN_BYTES
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let o ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes bytes1
      match o with
      | none => ok (core.result.Result.Err Abort.Malformed)
      | some p => ok (core.result.Result.Ok (nunatak.proof.Coin.Point p))

/-- [nunatak_stateless::check::coin_place]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.coin_place (level : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  if level = 0#usize
  then ok (0#usize, check.FIRST_COIN_BYTES)
  else
    let i ← level - 1#usize
    let i1 ← i * check.COIN_BYTES
    let i2 ← check.FIRST_COIN_BYTES + i1
    ok (i2, check.COIN_BYTES)

/-- [nunatak_stateless::check::shared]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.shared
  (key : Array Std.U8 32#usize) (verifier : Slice Std.U8)
  (prover_view : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice prover_view)
  oracle.prf key verifier s

/-- [nunatak_stateless::check::levels_bytes]: loop body 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.levels_bytes_loop0.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (slots : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v j
    let i1 ← lift (UScalar.cast .Usize i)
    let slots1 ← slots + i1
    ok (cont (iter1, slots1))

/-- [nunatak_stateless::check::levels_bytes]: loop 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.levels_bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (slots : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, slots1) => check.levels_bytes_loop0.body v iter1 slots1)
    (iter, slots)

/-- [nunatak_stateless::check::levels_bytes]: loop body 1:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.levels_bytes_loop1.body
  (counts : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (total : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        counts i
    let i2 ← i1 * check.FIELD_BYTES
    let total1 ← total + i2
    ok (cont (iter1, total1))

/-- [nunatak_stateless::check::levels_bytes]: loop 1:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.levels_bytes_loop1
  (iter : core.ops.range.Range Std.Usize) (counts : alloc.vec.Vec Std.Usize)
  (total : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, total1) => check.levels_bytes_loop1.body counts iter1 total1)
    (iter, total)

/-- [nunatak_stateless::check::levels_bytes]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.levels_bytes
  (rel : adder.Rel) (words : Std.Usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len rel.products
  let slots ←
    check.levels_bytes_loop0 { start := 0#usize, «end» := i } rel.products
      0#usize
  let i1 ← slots * 64#usize
  let i2 ← i1 * words
  let i3 ← i2 / nunatak.params.LANES
  let counts ← nunatak.proof.sent i3
  let i4 := alloc.vec.Vec.len counts
  check.levels_bytes_loop1 { start := 0#usize, «end» := i4 } counts 0#usize

/-- [nunatak_stateless::check::prove_level]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.prove_level
  (prover : nunatak.proof.Prover nunatak.field.Gf256 Std.U8)
  (chain : check.Chain) (level : Std.Usize) (with_v1 : mldsa.keccak.Stream)
  (with_v2 : mldsa.keccak.Stream) (levels : alloc.vec.Vec Std.U8)
  (coins : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × (nunatak.proof.Prover
    nunatak.field.Gf256 Std.U8) × check.Chain × mldsa.keccak.Stream ×
    mldsa.keccak.Stream × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let coin ← check.Chain.coin chain level
  let b ← check.coin_bytes coin
  let s := alloc.vec.Vec.deref b
  let coins1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 coins s
  let (r, prover1, with_v11, with_v21) ←
    nunatak.proof.Prover.level nunatak.field.Gf256.Insts.NunatakFieldFieldU8
      prover coin with_v1 with_v2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let chain1 ← check.Chain.absorb chain s1
    let s2 := alloc.vec.Vec.deref val
    let levels1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 levels s2
    ok (core.result.Result.Ok (), prover1, chain1, with_v11, with_v21, levels1,
      coins1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit Abort.Insts.CoreConvertFromAbort residual
    ok (r1, prover1, chain, with_v11, with_v21, levels, coins1)

/-- [nunatak_stateless::check::prove]: loop body 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.prove_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (prover : nunatak.proof.Prover nunatak.field.Gf256 Std.U8)
  (with_v1 : mldsa.keccak.Stream) (with_v2 : mldsa.keccak.Stream)
  (chain : check.Chain) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (nunatak.proof.Prover
    nunatak.field.Gf256 Std.U8) × mldsa.keccak.Stream × mldsa.keccak.Stream ×
    check.Chain × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × Bool ×
    Abort) (check.Chain × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
    Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (chain, v, v1, ok1, why))
  | some i =>
    if ok1
    then
      let (step, prover1, chain1, with_v11, with_v21, v2, v3) ←
        check.prove_level prover chain i with_v1 with_v2 v v1
      match step with
      | core.result.Result.Ok _ =>
        ok (cont (iter1, prover1, with_v11, with_v21, chain1, v2, v3, true,
          why))
      | core.result.Result.Err e =>
        ok (cont (iter1, prover1, with_v11, with_v21, chain1, v2, v3, false,
          e))
    else ok (cont (iter1, prover, with_v1, with_v2, chain, v, v1, false, why))

/-- [nunatak_stateless::check::prove]: loop 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.prove_loop
  (iter : core.ops.range.Range Std.Usize)
  (prover : nunatak.proof.Prover nunatak.field.Gf256 Std.U8)
  (with_v1 : mldsa.keccak.Stream) (with_v2 : mldsa.keccak.Stream)
  (chain : check.Chain) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (ok1 : Bool) (why : Abort) :
  Result (check.Chain × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × Bool
    × Abort)
  := do
  loop
    (fun (iter1, prover1, with_v11, with_v21, chain1, v2, v3, ok2, why1) =>
      check.prove_loop.body iter1 prover1 with_v11 with_v21 chain1 v2 v3 ok2
      why1)
    (iter, prover, with_v1, with_v2, chain, v, v1, ok1, why)

/-- [nunatak_stateless::check::prove]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.prove
  (v1 : adder.Rel) (v2 : adder.Rel) (words : Std.Usize)
  (key_v1 : Array Std.U8 32#usize) (key_v2 : Array Std.U8 32#usize)
  (salt : Array Std.U8 32#usize) (prover_view : Array Std.U8 64#usize) :
  Result (core.result.Result check.Proof Abort)
  := do
  let one ← check.lanes v1 words
  let two ← check.lanes v2 words
  let b ←
    core.cmp.PartialEq.ne.trait_default
      nunatak.proof.Shape.Insts.CoreCmpPartialEqShape one.shape two.shape
  if b
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s := alloc.vec.Vec.deref one.factors
    let s1 := alloc.vec.Vec.deref two.factors
    let r ←
      nunatak.proof.Prover.new nunatak.field.Gf256.Insts.NunatakFieldFieldU8
        one.shape s s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 ←
        lift (Array.to_slice
          (Array.make 8#usize [
            112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 118#u8, 49#u8
            ]))
      let with_v1 ← check.shared key_v1 s2 prover_view
      let s3 ←
        lift (Array.to_slice
          (Array.make 8#usize [
            112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 118#u8, 50#u8
            ]))
      let with_v2 ← check.shared key_v2 s3 prover_view
      let chain ← check.Chain.new salt prover_view
      let i ← check.levels_bytes v1 words
      let v := alloc.vec.Vec.with_capacity Std.U8 i
      let i1 ← check.COINS_LEN
      let v3 := alloc.vec.Vec.with_capacity Std.U8 i1
      let (chain1, v4, v5, ok1, why) ←
        check.prove_loop { start := 0#usize, «end» := nunatak.params.LEVELS }
          val with_v1 with_v2 chain v v3 true Abort.Malformed
      if ok1
      then
        let c ← check.Chain.coin chain1 nunatak.params.LEVELS
        let b1 ← check.coin_bytes c
        let s4 := alloc.vec.Vec.deref b1
        let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s4
        ok (core.result.Result.Ok { levels := v4, coins := v6 })
      else ok (core.result.Result.Err why)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        check.Proof Abort.Insts.CoreConvertFromAbort residual

/-- [nunatak_stateless::check::first_level]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.first_level
  (verifier : nunatak.proof.First nunatak.field.Gf256 Std.U8)
  (coins : Slice Std.U8) (level : Std.Usize)
  (prover_view : Array Std.U8 64#usize) (with_p : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × (nunatak.proof.First
    nunatak.field.Gf256 Std.U8) × mldsa.keccak.Stream)
  := do
  let («at», len) ← check.coin_place level
  let i ← «at» + len
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) coins { start := «at», «end» := i }
  let r ← check.coin_of s level prover_view
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, verifier1, with_p1) ←
      nunatak.proof.First.level nunatak.field.Gf256.Insts.NunatakFieldFieldU8
        verifier val with_p
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), verifier1, with_p1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit Abort.Insts.CoreConvertFromAbort residual
      ok (r2, verifier1, with_p1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, verifier, with_p)

/-- [nunatak_stateless::check::first]: loop body 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.first_loop.body
  (prover_view : Array Std.U8 64#usize) (coins : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (verifier : nunatak.proof.First nunatak.field.Gf256 Std.U8)
  (with_p : mldsa.keccak.Stream) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (nunatak.proof.First
    nunatak.field.Gf256 Std.U8) × mldsa.keccak.Stream × Bool × Abort)
    ((nunatak.proof.First nunatak.field.Gf256 Std.U8) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (verifier, ok1, why))
  | some i =>
    if ok1
    then
      let (step, verifier1, with_p1) ←
        check.first_level verifier coins i prover_view with_p
      match step with
      | core.result.Result.Ok _ =>
        ok (cont (iter1, verifier1, with_p1, true, why))
      | core.result.Result.Err e =>
        ok (cont (iter1, verifier1, with_p1, false, e))
    else ok (cont (iter1, verifier, with_p, false, why))

/-- [nunatak_stateless::check::first]: loop 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.first_loop
  (iter : core.ops.range.Range Std.Usize) (prover_view : Array Std.U8 64#usize)
  (coins : Slice Std.U8)
  (verifier : nunatak.proof.First nunatak.field.Gf256 Std.U8)
  (with_p : mldsa.keccak.Stream) (ok1 : Bool) (why : Abort) :
  Result ((nunatak.proof.First nunatak.field.Gf256 Std.U8) × Bool × Abort)
  := do
  loop
    (fun (iter1, verifier1, with_p1, ok2, why1) => check.first_loop.body
      prover_view coins iter1 verifier1 with_p1 ok2 why1)
    (iter, verifier, with_p, ok1, why)

/-- [nunatak_stateless::check::first]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.first
  (v1 : adder.Rel) (words : Std.Usize) (key_v1 : Array Std.U8 32#usize)
  (prover_view : Array Std.U8 64#usize) (coins : Slice Std.U8) :
  Result (core.result.Result (nunatak.field.Gf256 × nunatak.field.Gf256) Abort)
  := do
  let i := Slice.len coins
  let i1 ← check.COINS_LEN
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let one ← check.lanes v1 words
    let s := alloc.vec.Vec.deref one.factors
    let s1 := alloc.vec.Vec.deref one.linear
    let r ←
      nunatak.proof.First.new nunatak.field.Gf256.Insts.NunatakFieldFieldU8
        one.shape s s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 ←
        lift (Array.to_slice
          (Array.make 8#usize [
            112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 118#u8, 49#u8
            ]))
      let with_p ← check.shared key_v1 s2 prover_view
      let (verifier, ok1, why) ←
        check.first_loop { start := 0#usize, «end» := nunatak.params.LEVELS }
          prover_view coins val with_p true Abort.Malformed
      if ok1
      then
        let («at», len) ← check.coin_place nunatak.params.LEVELS
        let i2 ← «at» + len
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) coins
            { start := «at», «end» := i2 }
        let r1 ← check.coin_of s3 nunatak.params.LEVELS prover_view
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          match val1 with
          | nunatak.proof.Coin.Weights _ =>
            ok (core.result.Result.Err Abort.Malformed)
          | nunatak.proof.Coin.Oracle _ _ =>
            ok (core.result.Result.Err Abort.Malformed)
          | nunatak.proof.Coin.Point rho =>
            let r2 ←
              nunatak.proof.First.finish
                nunatak.field.Gf256.Insts.NunatakFieldFieldU8 verifier rho
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok val2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (nunatak.field.Gf256 × nunatak.field.Gf256)
                Abort.Insts.CoreConvertFromAbort residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (nunatak.field.Gf256 × nunatak.field.Gf256) (core.convert.FromSame
            Abort) residual
      else ok (core.result.Result.Err why)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (nunatak.field.Gf256 × nunatak.field.Gf256)
        Abort.Insts.CoreConvertFromAbort residual

/-- [nunatak_stateless::check::second_level]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.second_level
  (verifier : nunatak.proof.Second nunatak.field.Gf256 Std.U8)
  (chain : check.Chain) (level : Std.Usize) (levels : Slice Std.U8)
  («at» : Std.Usize) (len : Std.Usize) (with_p : mldsa.keccak.Stream) :
  Result ((core.result.Result wiped.Bytes Abort) × (nunatak.proof.Second
    nunatak.field.Gf256 Std.U8) × check.Chain × Std.Usize ×
    mldsa.keccak.Stream)
  := do
  let (r, at1) ← link.read levels «at» len
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let coin ← check.Chain.coin chain level
    let used ← check.coin_bytes coin
    let (r1, verifier1, with_p1) ←
      nunatak.proof.Second.level nunatak.field.Gf256.Insts.NunatakFieldFieldU8
        verifier coin val with_p
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let chain1 ← check.Chain.absorb chain val
      ok (core.result.Result.Ok used, verifier1, chain1, at1, with_p1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          wiped.Bytes Abort.Insts.CoreConvertFromAbort residual
      ok (r2, verifier1, chain, at1, with_p1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        wiped.Bytes (core.convert.FromSame Abort) residual
    ok (r1, verifier, chain, at1, with_p)

/-- [nunatak_stateless::check::second]: loop body 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.second_loop.body
  (levels : Slice Std.U8) (counts : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (verifier : nunatak.proof.Second nunatak.field.Gf256 Std.U8)
  (with_p : mldsa.keccak.Stream) (chain : check.Chain)
  (v : alloc.vec.Vec Std.U8) («at» : Std.Usize) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (nunatak.proof.Second
    nunatak.field.Gf256 Std.U8) × mldsa.keccak.Stream × check.Chain ×
    (alloc.vec.Vec Std.U8) × Std.Usize × Bool × Abort) ((nunatak.proof.Second
    nunatak.field.Gf256 Std.U8) × check.Chain × (alloc.vec.Vec Std.U8) ×
    Std.Usize × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (verifier, chain, v, «at», ok1, why))
  | some i =>
    if ok1
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          counts i
      let len ← i1 * check.FIELD_BYTES
      let (step, verifier1, chain1, at1, with_p1) ←
        check.second_level verifier chain i levels «at» len with_p
      match step with
      | core.result.Result.Ok coin =>
        let s := alloc.vec.Vec.deref coin
        let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
        ok (cont (iter1, verifier1, with_p1, chain1, v1, at1, true, why))
      | core.result.Result.Err e =>
        ok (cont (iter1, verifier1, with_p1, chain1, v, at1, false, e))
    else ok (cont (iter1, verifier, with_p, chain, v, «at», false, why))

/-- [nunatak_stateless::check::second]: loop 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.second_loop
  (iter : core.ops.range.Range Std.Usize) (levels : Slice Std.U8)
  (counts : alloc.vec.Vec Std.Usize)
  (verifier : nunatak.proof.Second nunatak.field.Gf256 Std.U8)
  (with_p : mldsa.keccak.Stream) (chain : check.Chain)
  (v : alloc.vec.Vec Std.U8) («at» : Std.Usize) (ok1 : Bool) (why : Abort) :
  Result ((nunatak.proof.Second nunatak.field.Gf256 Std.U8) × check.Chain ×
    (alloc.vec.Vec Std.U8) × Std.Usize × Bool × Abort)
  := do
  loop
    (fun (iter1, verifier1, with_p1, chain1, v1, at1, ok2, why1) =>
      check.second_loop.body levels counts iter1 verifier1 with_p1 chain1 v1
      at1 ok2 why1)
    (iter, verifier, with_p, chain, v, «at», ok1, why)

/-- [nunatak_stateless::check::second]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.second
  (v2 : adder.Rel) (words : Std.Usize) (key_v2 : Array Std.U8 32#usize)
  (salt : Array Std.U8 32#usize) (prover_view : Array Std.U8 64#usize)
  (levels : Slice Std.U8) :
  Result (core.result.Result ((nunatak.field.Gf256 × nunatak.field.Gf256) ×
    wiped.Bytes) Abort)
  := do
  let two ← check.lanes v2 words
  let i ← nunatak.proof.Shape.slots two.shape
  let counts ← nunatak.proof.sent i
  let s := alloc.vec.Vec.deref two.factors
  let s1 := alloc.vec.Vec.deref two.linear
  let r ←
    nunatak.proof.Second.new nunatak.field.Gf256.Insts.NunatakFieldFieldU8
      two.shape s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s2 ←
      lift (Array.to_slice
        (Array.make 8#usize [
          112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 118#u8, 50#u8
          ]))
    let with_p ← check.shared key_v2 s2 prover_view
    let chain ← check.Chain.new salt prover_view
    let i1 ← check.COINS_LEN
    let v := alloc.vec.Vec.with_capacity Std.U8 i1
    let (verifier, chain1, v1, «at», ok1, why) ←
      check.second_loop { start := 0#usize, «end» := nunatak.params.LEVELS }
        levels counts val with_p chain v 0#usize true Abort.Malformed
    if ok1
    then
      let i2 := Slice.len levels
      if «at» != i2
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let last ← check.Chain.coin chain1 nunatak.params.LEVELS
        let b ← check.coin_bytes last
        let s3 := alloc.vec.Vec.deref b
        let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s3
        match last with
        | nunatak.proof.Coin.Weights _ =>
          ok (core.result.Result.Err Abort.Malformed)
        | nunatak.proof.Coin.Oracle _ _ =>
          ok (core.result.Result.Err Abort.Malformed)
        | nunatak.proof.Coin.Point rho =>
          let r1 ←
            nunatak.proof.Second.finish
              nunatak.field.Gf256.Insts.NunatakFieldFieldU8 verifier rho
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (val1, v3))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((nunatak.field.Gf256 × nunatak.field.Gf256) × wiped.Bytes)
              Abort.Insts.CoreConvertFromAbort residual
    else ok (core.result.Result.Err why)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((nunatak.field.Gf256 × nunatak.field.Gf256) × wiped.Bytes)
      Abort.Insts.CoreConvertFromAbort residual

/-- [nunatak_stateless::check::misses]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.misses
  (u : nunatak.field.Gf256) (v : nunatak.field.Gf256)
  (z1 : nunatak.field.Gf256) (z2 : nunatak.field.Gf256) :
  Result Std.U64
  := do
  let g ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.mul u v
  let g1 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.sub g z1
  let g2 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.sub g1 z2
  let i ← Array.index_usize g2 0#usize
  let i1 ← Array.index_usize g2 1#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize g2 2#usize
  let i4 ← lift (i2 ||| i3)
  let i5 ← Array.index_usize g2 3#usize
  ok (i4 ||| i5)

/-- [nunatak_stateless::check::differs]: loop body 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.check.differs_loop.body
  (a : Array Std.U8 64#usize) (b : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (diff : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done diff)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let diff1 ← lift (diff ||| i3)
    ok (cont (iter1, diff1))

/-- [nunatak_stateless::check::differs]: loop 0:
    Source: 'nunatak-stateless/src/check.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.check.differs_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (b : Array Std.U8 64#usize) (diff : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, diff1) => check.differs_loop.body a b iter1 diff1)
    (iter, diff)

/-- [nunatak_stateless::check::differs]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.differs
  (a : Array Std.U8 64#usize) (b : Array Std.U8 64#usize) :
  Result Std.U64
  := do
  let diff ←
    check.differs_loop { start := 0#usize, «end» := 64#usize } a b 0#u8
  ok (UScalar.cast .U64 diff)

/-- [nunatak_stateless::check::pair_bytes]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.pair_bytes
  (pair : (nunatak.field.Gf256 × nunatak.field.Gf256)) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let (g, g1) := pair
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := check.FIELD_BYTES }
  let s1 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes g s
  let out1 := index_mut_back s1
  let (s2, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out1
      { start := check.FIELD_BYTES }
  let s3 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes g1 s2
  ok (index_mut_back1 s3)

/-- [nunatak_stateless::check::pair_from]:
    Source: 'nunatak-stateless/src/check.rs' -/
def _root_.nunatak_stateless.check.pair_from
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result (nunatak.field.Gf256 × nunatak.field.Gf256) Abort)
  := do
  let i := Slice.len bytes1
  let i1 ← 2#usize * check.FIELD_BYTES
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes1
        { «end» := check.FIELD_BYTES }
    let o ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes s
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
        { start := check.FIELD_BYTES }
    let o1 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes s1
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some a =>
      match o1 with
      | none => ok (core.result.Result.Err Abort.Malformed)
      | some b => ok (core.result.Result.Ok (a, b))

end nunatak_stateless
