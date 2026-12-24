-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Labels
import Rust.MoulinMPC.Funs.RingInt192
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.RingResidues
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::sample::Draws}::fresh]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Draws.fresh
  (fresh : moulin_core.hash.Stream) : Result engine.sample.Draws := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
  let key ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) key
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s1) ← moulin_core.hash.Stream.fill fresh s
  let v2 := deref_mut_back1 s1
  let key1 := deref_mut_back v2
  ok key1

/-- [moulin_mpc::engine::sample::weights]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.weights_loop.body
  (weights : Array ring.int192.I192 51#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array ring.int192.I192 51#usize) × Std.Usize) (Array
    ring.int192.I192 51#usize))
  := do
  if i < 51#usize
  then
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize weights i1
    let i3 ← ring.int192.I192.mul_u64 i2 7#u64
    let i4 ←
      if i = 1#usize
      then ok ring.int192.I192.ONE
      else do
           let i5 ← i - 2#usize
           Array.index_usize weights i5
    let i5 ← ring.int192.I192.sub i3 i4
    let a ← Array.update weights i i5
    let i6 ← i + 1#usize
    ok (cont (a, i6))
  else ok (done weights)

/-- [moulin_mpc::engine::sample::weights]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.weights_loop
  (weights : Array ring.int192.I192 51#usize) (i : Std.Usize) :
  Result (Array ring.int192.I192 51#usize)
  := do
  loop
    (fun (weights1, i1) => engine.sample.weights_loop.body weights1 i1)
    (weights, i)

/-- [moulin_mpc::engine::sample::weights]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.weights : Result (Array ring.int192.I192 51#usize) := do
  let weights := Array.repeat 51#usize ring.int192.I192.ONE
  engine.sample.weights_loop weights 1#usize

/-- [moulin_mpc::engine::sample::WEIGHTS]
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.sample.WEIGHTS : Result (Array ring.int192.I192 51#usize) :=
  engine.sample.weights

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::pieces]: loop body 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.Chain.pieces_loop0_loop0.body
  {L : Std.Usize} (weight : ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize) (pieces : Array Std.U64 L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 L))
    (Array Std.U64 L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pieces)
  | some l =>
    let i ← lift (UScalar.cast .U32 l)
    let i1 ← 32#u32 * i
    let i2 ← ring.int192.I192.shr weight i1
    let i3 ← Array.index_usize i2 0#usize
    let i4 ← lift (i3 &&& 4294967295#u64)
    let a ← Array.update pieces l i4
    ok (cont (iter1, a))

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::pieces]: loop 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.Chain.pieces_loop0_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (weight : ring.int192.I192) (pieces : Array Std.U64 L) :
  Result (Array Std.U64 L)
  := do
  loop
    (fun (iter1, pieces1) => engine.sample.Chain.pieces_loop0_loop0.body weight
      iter1 pieces1)
    (iter, pieces)

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::pieces]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.Chain.pieces_loop0.body
  {L : Std.Usize} (i : Std.Usize) (i1 : ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 L)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 L))) (alloc.vec.Vec (Array Std.U64 L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let weight ←
      if k < i
      then do
           let a ← engine.sample.WEIGHTS
           Array.index_usize a k
      else ok i1
    let pieces := Array.repeat L 0#u64
    let i2 ← ring.int192.I192.bits weight
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← 32#usize * L
    massert (i3 <= i4)
    let pieces1 ←
      engine.sample.Chain.pieces_loop0_loop0 { start := 0#usize, «end» := L }
        weight pieces
    let out1 ← alloc.vec.Vec.push out pieces1
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::pieces]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.Chain.pieces_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : ring.int192.I192) (out : alloc.vec.Vec (Array Std.U64 L)) :
  Result (alloc.vec.Vec (Array Std.U64 L))
  := do
  loop
    (fun (iter1, out1) => engine.sample.Chain.pieces_loop0.body i i1 iter1
      out1)
    (iter, out)

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::pieces]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Chain.pieces
  (L : Std.Usize) (self : engine.params.Chain) :
  Result (alloc.vec.Vec (Array Std.U64 L))
  := do
  let i ← ring.int192.I192.bits self.extra
  let i1 ← lift (UScalar.cast_fromBool .Usize (i > 0#u32))
  let count ← self.draws + i1
  engine.sample.Chain.pieces_loop0 { start := 0#usize, «end» := count }
    self.draws self.extra (alloc.vec.Vec.new (Array Std.U64 L))

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::sample::Draws}::stream]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Draws.stream
  (self : engine.sample.Draws) («name» : Str) (index : Std.U16) :
  Result moulin_core.hash.Stream
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self
  let s := alloc.vec.Vec.deref v
  let s1 ← core.str.Str.as_bytes «name»
  let a ← lift (core.num.U16.to_le_bytes index)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  moulin_core.hash.g_under s labels.DRAW s3

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::sample::Draws}::first]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Draws.first
  (self : engine.sample.Draws) («name» : Str) (number : Std.Usize) :
  Result moulin_core.hash.Stream
  := do
  let i ← 1#usize <<< 14#i32
  massert (number < i)
  let i1 ← lift (UScalar.cast .U16 number)
  let i2 ← 4#u16 * i1
  engine.sample.Draws.stream self «name» i2

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::sample::Draws}::four]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Draws.four
  (self : engine.sample.Draws) («name» : Str) (number : Std.Usize) :
  Result moulin_core.hash.Four
  := do
  let i ← lift (UScalar.cast .U16 number)
  let k ← 4#u16 * i
  let s ← engine.sample.Draws.first self «name» number
  let i1 ← k + 1#u16
  let s1 ← engine.sample.Draws.stream self «name» i1
  let i2 ← k + 2#u16
  let s2 ← engine.sample.Draws.stream self «name» i2
  let i3 ← k + 3#u16
  let s3 ← engine.sample.Draws.stream self «name» i3
  moulin_core.hash.Four.new (Array.make 4#usize [ s, s1, s2, s3 ])

/-- [moulin_mpc::engine::sample::sums]: loop body 3:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop0_loop0_loop0.body
  {L : Std.Usize} (pieces : alloc.vec.Vec (Array Std.U64 L)) (k : Std.Usize)
  (drawn : Array Std.U64 4#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) L)) (Array (Array Std.U64 4#usize) L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let a ← Array.index_usize sums l
    let i ← Array.index_usize a j
    let i1 ← Array.index_usize drawn j
    let i2 ← lift (i1 &&& 511#u64)
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        L)) pieces k
    let i3 ← Array.index_usize a1 l
    let i4 ← lift (i3 &&& 4294967295#u64)
    let i5 ← lift (core.num.U64.wrapping_mul i2 i4)
    let i6 ← lift (core.num.U64.wrapping_add i i5)
    let (a2, index_mut_back) ← Array.index_mut_usize sums l
    let a3 ← Array.update a2 j i6
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [moulin_mpc::engine::sample::sums]: loop 3:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop0_loop0_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (pieces : alloc.vec.Vec (Array Std.U64 L))
  (sums : Array (Array Std.U64 4#usize) L) (k : Std.Usize)
  (drawn : Array Std.U64 4#usize) (l : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) L)
  := do
  loop
    (fun (iter1, sums1) => engine.sample.sums_loop0_loop0_loop0_loop0.body
      pieces k drawn l iter1 sums1)
    (iter, sums)

/-- [moulin_mpc::engine::sample::sums]: loop body 2:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop0_loop0.body
  {L : Std.Usize} (pieces : alloc.vec.Vec (Array Std.U64 L)) (k : Std.Usize)
  (drawn : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) L)) (Array (Array Std.U64 4#usize) L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let sums1 ←
      engine.sample.sums_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := 4#usize } pieces sums k drawn l
    ok (cont (iter1, sums1))

/-- [moulin_mpc::engine::sample::sums]: loop 2:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop0_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (pieces : alloc.vec.Vec (Array Std.U64 L))
  (sums : Array (Array Std.U64 4#usize) L) (k : Std.Usize)
  (drawn : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) L)
  := do
  loop
    (fun (iter1, sums1) => engine.sample.sums_loop0_loop0_loop0.body pieces k
      drawn iter1 sums1)
    (iter, sums)

/-- [moulin_mpc::engine::sample::sums]: loop body 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop0.body
  {L : Std.Usize} (pieces : alloc.vec.Vec (Array Std.U64 L))
  (iter : core.ops.range.Range Std.Usize) (scan : moulin_core.gauss.scan.Scan)
  (sums : Array (Array Std.U64 4#usize) L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.gauss.scan.Scan × (Array (Array Std.U64 4#usize) L))
    (moulin_core.gauss.scan.Scan × (Array (Array Std.U64 4#usize) L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (scan, sums))
  | some k =>
    let (drawn, scan1) ← moulin_core.gauss.scan.Scan.next scan
    let sums1 ←
      engine.sample.sums_loop0_loop0_loop0 { start := 0#usize, «end» := L }
        pieces sums k drawn
    ok (cont (iter1, scan1, sums1))

/-- [moulin_mpc::engine::sample::sums]: loop 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (scan : moulin_core.gauss.scan.Scan)
  (pieces : alloc.vec.Vec (Array Std.U64 L))
  (sums : Array (Array Std.U64 4#usize) L) :
  Result (moulin_core.gauss.scan.Scan × (Array (Array Std.U64 4#usize) L))
  := do
  loop
    (fun (iter1, scan1, sums1) => engine.sample.sums_loop0_loop0.body pieces
      iter1 scan1 sums1)
    (iter, scan, sums)

/-- [moulin_mpc::engine::sample::sums]: loop body 5:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop1_loop0.body
  {L : Std.Usize} (first : Std.Usize) (sums : Array (Array Std.U64 4#usize) L)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Array.index_usize sums l
    let i ← Array.index_usize a j
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) out
    let i1 ← 4#usize * first
    let i2 ← i1 + j
    let i3 ← L * i2
    let i4 ← i3 + l
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i4
    let v1 := index_mut_back i
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::sample::sums]: loop 5:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop1_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (first : Std.Usize)
  (sums : Array (Array Std.U64 4#usize) L) (j : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => engine.sample.sums_loop0_loop1_loop0.body first sums
      j iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::sample::sums]: loop body 4:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop1.body
  {L : Std.Usize} (first : Std.Usize) (sums : Array (Array Std.U64 4#usize) L)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      engine.sample.sums_loop0_loop1_loop0 { start := 0#usize, «end» := L } out
        first sums j
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::sample::sums]: loop 4:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.sums_loop0_loop1
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (first : Std.Usize)
  (sums : Array (Array Std.U64 4#usize) L) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => engine.sample.sums_loop0_loop1.body first sums iter1
      out1)
    (iter, out)

/-- [moulin_mpc::engine::sample::sums]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.sums_loop0.body
  {L : Std.Usize} (pieces : alloc.vec.Vec (Array Std.U64 L))
  (iter : core.ops.range.Range Std.Usize) (scan : moulin_core.gauss.scan.Scan)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.gauss.scan.Scan × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U64))) (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some first =>
    let a := Array.repeat 4#usize 0#u64
    let sums := Array.repeat L a
    let i := alloc.vec.Vec.len pieces
    let (scan1, sums1) ←
      engine.sample.sums_loop0_loop0 { start := 0#usize, «end» := i } scan
        pieces sums
    let out1 ←
      engine.sample.sums_loop0_loop1 { start := 0#usize, «end» := 4#usize } out
        first sums1
    ok (cont (iter1, scan1, out1))

/-- [moulin_mpc::engine::sample::sums]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.sums_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (scan : moulin_core.gauss.scan.Scan)
  (pieces : alloc.vec.Vec (Array Std.U64 L))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, scan1, out1) => engine.sample.sums_loop0.body pieces iter1
      scan1 out1)
    (iter, scan, out)

/-- [moulin_mpc::engine::sample::sums]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.sums
  (L : Std.Usize) (draws : engine.sample.Draws) («name» : Str)
  (number : Std.Usize) (chain : engine.params.Chain) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  let f ← engine.sample.Draws.four draws «name» number
  let scan ← moulin_core.gauss.scan.Scan.new f
  let pieces ← engine.sample.Chain.pieces L chain
  let i ← count + 3#usize
  let i1 ← i / 4#usize
  let i2 ← i1 * 4#usize
  let i3 ← L * i2
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let i4 ← count + 3#usize
  let i5 ← i4 / 4#usize
  engine.sample.sums_loop0 { start := 0#usize, «end» := i5 } scan pieces out

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::sum]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.Chain.sum_loop.body
  (i : Std.Usize) (sum : ring.int192.I192) (i1 : Std.Usize) :
  Result (ControlFlow (ring.int192.I192 × Std.Usize) ring.int192.I192)
  := do
  if i1 < i
  then
    let a ← engine.sample.WEIGHTS
    let i2 ← Array.index_usize a i1
    let sum1 ← ring.int192.I192.add sum i2
    let i3 ← i1 + 1#usize
    ok (cont (sum1, i3))
  else ok (done sum)

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::sum]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.Chain.sum_loop
  (i : Std.Usize) (sum : ring.int192.I192) (i1 : Std.Usize) :
  Result ring.int192.I192
  := do
  loop
    (fun (sum1, i2) => engine.sample.Chain.sum_loop.body i sum1 i2)
    (sum, i1)

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::sum]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.sample.Chain.sum
  (self : engine.params.Chain) : Result ring.int192.I192 := do
  engine.sample.Chain.sum_loop self.draws self.extra 0#usize

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::bias]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Chain.bias
  (self : engine.params.Chain) : Result ring.int192.I192 := do
  let i ← engine.sample.Chain.sum self
  ring.int192.I192.mul_u64 i moulin_core.gauss.scan.BIAS

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::top]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Chain.top
  (self : engine.params.Chain) : Result ring.int192.I192 := do
  let i ← engine.sample.Chain.sum self
  let s ← lift (Array.to_slice moulin_core.gauss.tables.WIDE)
  let i1 := Slice.len s
  let i2 ← lift (UScalar.cast .U64 i1)
  ring.int192.I192.mul_u64 i i2

/-- [moulin_mpc::engine::sample::narrow]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.narrow_loop.body
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (bias : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) sums
    let i1 ← 2#usize * i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) sums
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i4
    let i6 ← i5 <<< 32#i32
    let i7 ← lift (core.num.U64.wrapping_add i2 i6)
    let i8 ← lift (core.num.U64.wrapping_sub i7 bias)
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v2 i
    let i9 ← lift (UScalar.hcast .I64 i8)
    let v3 := index_mut_back i9
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::sample::narrow]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.narrow_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (bias : Std.U64)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, out1) => engine.sample.narrow_loop.body sums bias iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::sample::narrow]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.narrow
  (draws : engine.sample.Draws) («name» : Str) (number : Std.Usize)
  (chain : engine.params.Chain) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← engine.sample.Chain.top chain
  let i1 ← ring.int192.I192.bits i
  massert (i1 <= 62#u32)
  let sums ← engine.sample.sums 2#usize draws «name» number chain count
  let i2 ← engine.sample.Chain.bias chain
  let bias ← Array.index_usize i2 0#usize
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  engine.sample.narrow_loop { start := 0#usize, «end» := count } sums bias out

/-- [moulin_mpc::engine::sample::small]: loop body 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.small_loop0_loop0.body
  (first : Std.Usize) (drawn : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize drawn j
    let i1 ← lift (core.num.U64.wrapping_sub i moulin_core.gauss.scan.BIAS)
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out
    let i2 ← 4#usize * first
    let i3 ← i2 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        i3
    let i4 ← lift (UScalar.hcast .I64 i1)
    let v1 := index_mut_back i4
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::sample::small]: loop 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.small_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (first : Std.Usize)
  (drawn : Array Std.U64 4#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, out1) => engine.sample.small_loop0_loop0.body first drawn
      iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::sample::small]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.small_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (scan : moulin_core.gauss.scan.SmallScan)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.gauss.scan.SmallScan × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.I64))) (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some first =>
    let (drawn, scan1) ← moulin_core.gauss.scan.SmallScan.next scan
    let out1 ←
      engine.sample.small_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        out first drawn
    ok (cont (iter1, scan1, out1))

/-- [moulin_mpc::engine::sample::small]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.small_loop0
  (iter : core.ops.range.Range Std.Usize)
  (scan : moulin_core.gauss.scan.SmallScan)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, scan1, out1) => engine.sample.small_loop0.body iter1 scan1
      out1)
    (iter, scan, out)

/-- [moulin_mpc::engine::sample::small]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.small
  (draws : engine.sample.Draws) («name» : Str) (number : Std.Usize)
  (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← count / 4#usize
  let i1 ← i * 4#usize
  massert (i1 = count)
  let f ← engine.sample.Draws.four draws «name» number
  let scan ← moulin_core.gauss.scan.SmallScan.new f
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let i2 ← count / 4#usize
  engine.sample.small_loop0 { start := 0#usize, «end» := i2 } scan out

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::plain]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Chain.plain
  (draws : Std.Usize) : Result engine.params.Chain := do
  ok { draws, extra := ring.int192.I192.ZERO }

/-- [moulin_mpc::engine::sample::residues]: loop body 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.residues_loop0_loop0.body
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stream : moulin_core.hash.Stream) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × (Slice Std.U64)) (moulin_core.hash.Stream ×
    (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, row))
  | some i =>
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let (i1, stream1) ← ring.prime.Prime.draw p stream
    let s ← Slice.update row i i1
    ok (cont (iter1, stream1, s))

/-- [moulin_mpc::engine::sample::residues]: loop 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.residues_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (g : Std.Usize) (row : Slice Std.U64) :
  Result (moulin_core.hash.Stream × (Slice Std.U64))
  := do
  loop
    (fun (iter1, stream1, row1) => engine.sample.residues_loop0_loop0.body g
      iter1 stream1 row1)
    (iter, stream, row)

/-- [moulin_mpc::engine::sample::residues]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.residues_loop0.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stream : moulin_core.hash.Stream) (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let (row, row_mut_back) ← ring.residues.Residues.row_mut out g
    let (stream1, row1) ←
      engine.sample.residues_loop0_loop0 { start := 0#usize, «end» := count }
        stream g row
    let out1 := row_mut_back row1
    ok (cont (iter1, stream1, out1))

/-- [moulin_mpc::engine::sample::residues]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.residues_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (stream : moulin_core.hash.Stream) (out : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, stream1, out1) => engine.sample.residues_loop0.body count
      iter1 stream1 out1)
    (iter, stream, out)

/-- [moulin_mpc::engine::sample::residues]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.residues
  (draws : engine.sample.Draws) («name» : Str) (number : Std.Usize)
  (modulus : ring.prime.Modulus) (count : Std.Usize) :
  Result ring.residues.Residues
  := do
  let stream ← engine.sample.Draws.first draws «name» number
  let out ← ring.residues.Residues.zero modulus count
  let i ← ring.prime.Modulus.first modulus
  let i1 ← ring.prime.Modulus.end modulus
  engine.sample.residues_loop0 { start := i, «end» := i1 } count stream out

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Chain}::times]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Chain.times
  (draws : Std.Usize) (k : Std.U64) : Result engine.params.Chain := do
  let a ← engine.sample.WEIGHTS
  let i ← draws - 1#usize
  let i1 ← Array.index_usize a i
  let i2 ← ring.int192.I192.mul_u64 i1 k
  ok { draws, extra := i2 }

/-- [moulin_mpc::engine::sample::{moulin_mpc::engine::params::Interval}::outside]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.Interval.outside
  (self : engine.params.Interval) (x : ring.int192.I192) : Result Std.U64 := do
  let inner ← ring.int192.I192.sub self.size self.margin
  let i ← ring.int192.I192.negate inner
  let i1 ← ring.int192.I192.less x i
  let i2 ← ring.int192.I192.less x inner
  let i3 ← lift (~~~ i2)
  ok (i1 ||| i3)

/-- [moulin_mpc::engine::sample::masked]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.masked_loop.body
  (bytes : Array Std.U8 24#usize) (iter : core.ops.range.Range Std.Usize)
  (mask : ring.int192.I192) (words : Array Std.U64 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ring.int192.I192 ×
    (Array Std.U64 3#usize)) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some b =>
    let i ← Array.index_usize bytes b
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← b % 8#usize
    let i3 ← 8#usize * i2
    let i4 ← i1 <<< i3
    let i5 ← b / 8#usize
    let i6 ← Array.index_usize mask i5
    let i7 ← lift (i4 &&& i6)
    let i8 ← b / 8#usize
    let i9 ← Array.index_usize words i8
    let i10 ← lift (i9 ||| i7)
    let a ← Array.update words i8 i10
    ok (cont (iter1, mask, a))

/-- [moulin_mpc::engine::sample::masked]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.masked_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 24#usize)
  (mask : ring.int192.I192) (words : Array Std.U64 3#usize) :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, mask1, words1) => engine.sample.masked_loop.body bytes iter1
      mask1 words1)
    (iter, mask, words)

/-- [moulin_mpc::engine::sample::masked]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.masked
  (bytes : Array Std.U8 24#usize) (length : Std.Usize)
  (mask : ring.int192.I192) :
  Result ring.int192.I192
  := do
  let words := Array.repeat 3#usize 0#u64
  let words1 ←
    engine.sample.masked_loop { start := 0#usize, «end» := length } bytes mask
      words
  ok words1

/-- [moulin_mpc::engine::sample::interval]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.interval_loop.body
  (i : ring.int192.I192) (count : Std.Usize) (range : ring.int192.I192)
  (length : Std.Usize) (mask : ring.int192.I192)
  (stream : moulin_core.hash.Stream)
  (bytes : moulin_core.secret.Secret (Array Std.U8 24#usize))
  (out : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (room : Std.Usize) :
  Result (ControlFlow (moulin_core.hash.Stream × (moulin_core.secret.Secret
    (Array Std.U8 24#usize)) × (moulin_core.secret.Secret (alloc.vec.Vec
    ring.int192.I192)) × Std.Usize) (moulin_core.secret.Secret (alloc.vec.Vec
    ring.int192.I192)))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) out
  let i1 := alloc.vec.Vec.len v
  if i1 < count
  then
    let (a, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 24#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := length }
    let (stream1, s1) ← moulin_core.hash.Stream.fill stream s
    let a1 := index_mut_back s1
    let bytes1 := deref_mut_back a1
    let a2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 24#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
    let x ← engine.sample.masked a2 length mask
    let i2 ← ring.int192.I192.less x range
    let i3 ← ct.open core.marker.CopyU64 i2
    let room1 ← room - 1#usize
    if i3 != 0#u64
    then
      let i4 ← ring.int192.I192.sub x i
      let out1 ←
        moulin_core.secret.SecretVec.push
          ring.int192.I192.Insts.ZeroizeDefaultIsZeroes out i4
      ok (cont (stream1, bytes1, out1, ring.prime.TRIES))
    else
      if room1 = 0#usize
      then
        let out1 ←
          moulin_core.secret.SecretVec.push
            ring.int192.I192.Insts.ZeroizeDefaultIsZeroes out
            ring.int192.I192.ZERO
        ok (cont (stream1, bytes1, out1, ring.prime.TRIES))
      else ok (cont (stream1, bytes1, out, room1))
  else ok (done out)

/-- [moulin_mpc::engine::sample::interval]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.interval_loop
  (i : ring.int192.I192) (count : Std.Usize) (stream : moulin_core.hash.Stream)
  (range : ring.int192.I192) (length : Std.Usize) (mask : ring.int192.I192)
  (bytes : moulin_core.secret.Secret (Array Std.U8 24#usize))
  (out : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (room : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  := do
  loop
    (fun (stream1, bytes1, out1, room1) => engine.sample.interval_loop.body i
      count range length mask stream1 bytes1 out1 room1)
    (stream, bytes, out, room)

/-- [moulin_mpc::engine::sample::interval]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.interval
  (draws : engine.sample.Draws) («name» : Str) (number : Std.Usize)
  (interval : engine.params.Interval) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  := do
  let stream ← engine.sample.Draws.first draws «name» number
  let range ← ring.int192.I192.shl interval.size 1#u32
  let i ← ring.int192.I192.bits range
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 + 7#usize
  let length ← i2 / 8#usize
  let i3 ← ring.int192.I192.bits range
  let i4 ← ring.int192.I192.pow2 i3
  let mask ← ring.int192.I192.sub i4 ring.int192.I192.ONE
  let a := Array.repeat 24#usize 0#u8
  let bytes ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 24#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let v := alloc.vec.Vec.with_capacity ring.int192.I192 count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v
  engine.sample.interval_loop interval.size count stream range length mask
    bytes out ring.prime.TRIES

/-- [moulin_mpc::engine::sample::reduce]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.reduce_loop0.body
  (prime : ring.prime.Prime) (iter : core.ops.range.Range Std.Usize)
  (factors : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some l =>
    let i ← lift (UScalar.cast .U32 l)
    let i1 ← 32#u32 * i
    let i2 ← ring.int192.I192.pow2 i1
    let i3 ← ring.prime.Prime.of_big prime i2
    let i4 ← ring.prime.Prime.grow prime i3
    let a ← Array.update factors l i4
    ok (cont (iter1, a))

/-- [moulin_mpc::engine::sample::reduce]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.reduce_loop0
  (iter : core.ops.range.Range Std.Usize) (prime : ring.prime.Prime)
  (factors : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, factors1) => engine.sample.reduce_loop0.body prime iter1
      factors1)
    (iter, factors)

/-- [moulin_mpc::engine::sample::reduce]: loop body 2:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.reduce_loop1_loop0.body
  (sums : Slice Std.U64) (factors : Array Std.U64 4#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let i1 ← 4#usize * i
    let i2 ← i1 + l
    let i3 ← Slice.index_usize sums i2
    let i4 ← lift (UScalar.hcast .I64 i3)
    let i5 ← Array.index_usize factors l
    let i6 ← ring.prime.product i4 i5
    let x1 ← lift (core.num.I128.wrapping_add x i6)
    ok (cont (iter1, x1))

/-- [moulin_mpc::engine::sample::reduce]: loop 2:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.reduce_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (factors : Array Std.U64 4#usize) (i : Std.Usize) (x : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, x1) => engine.sample.reduce_loop1_loop0.body sums factors i
      iter1 x1)
    (iter, x)

/-- [moulin_mpc::engine::sample::reduce]: loop body 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.reduce_loop1.body
  (prime : ring.prime.Prime) (sums : Slice Std.U64)
  (factors : Array Std.U64 4#usize) (bias : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let x ← -. bias
    let x1 ←
      engine.sample.reduce_loop1_loop0 { start := 0#usize, «end» := 4#usize }
        sums factors i x
    let i1 ← ring.prime.Prime.shrink prime x1
    let s ← Slice.update out i i1
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::sample::reduce]: loop 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.reduce_loop1
  (iter : core.ops.range.Range Std.Usize) (prime : ring.prime.Prime)
  (sums : Slice Std.U64) (out : Slice Std.U64)
  (factors : Array Std.U64 4#usize) (bias : Std.I128) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => engine.sample.reduce_loop1.body prime sums factors
      bias iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::sample::reduce]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.reduce
  (prime : ring.prime.Prime) (sums : Slice Std.U64) (bias : ring.int192.I192)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let factors := Array.repeat 4#usize 0#u64
  let i ← ring.prime.Prime.of_big prime bias
  let i1 ← ring.prime.Prime.grow prime i
  let bias1 ← lift (UScalar.hcast .I128 i1)
  let factors1 ←
    engine.sample.reduce_loop0 { start := 0#usize, «end» := 4#usize } prime
      factors
  let i2 := Slice.len out
  engine.sample.reduce_loop1 { start := 0#usize, «end» := i2 } prime sums out
    factors1 bias1

/-- [moulin_mpc::engine::sample::residues_of]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.residues_of_loop.body
  (chain : engine.params.Chain)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (mod_q : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mod_q)
  | some g =>
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) sums
    let s := alloc.vec.Vec.deref v
    let i ← engine.sample.Chain.bias chain
    let (s1, row_mut_back) ← ring.residues.Residues.row_mut mod_q g
    let s2 ← engine.sample.reduce p s i s1
    let mod_q1 := row_mut_back s2
    ok (cont (iter1, mod_q1))

/-- [moulin_mpc::engine::sample::residues_of]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.residues_of_loop
  (iter : core.ops.range.Range Std.Usize) (chain : engine.params.Chain)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (mod_q : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, mod_q1) => engine.sample.residues_of_loop.body chain sums
      iter1 mod_q1)
    (iter, mod_q)

/-- [moulin_mpc::engine::sample::residues_of]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.residues_of
  (draws : engine.sample.Draws) («name» : Str) (number : Std.Usize)
  (chain : engine.params.Chain) (count : Std.Usize) :
  Result (ring.residues.Residues × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U64)))
  := do
  let sums ← engine.sample.sums 4#usize draws «name» number chain count
  let mod_q ← ring.residues.Residues.zero ring.prime.Modulus.Q1 count
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let mod_p ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let mod_q1 ←
    engine.sample.residues_of_loop { start := 0#usize, «end» := 4#usize } chain
      sums mod_q
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) sums
  let s := alloc.vec.Vec.deref v1
  let i ← engine.sample.Chain.bias chain
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) mod_p
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let p ← ring.prime.FIELD
  let s2 ← engine.sample.reduce p s i s1
  let v3 := deref_mut_back1 s2
  let mod_p1 := deref_mut_back v3
  ok (mod_q1, mod_p1)

/-- [moulin_mpc::engine::sample::uniform]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.uniform_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let p ← ring.prime.FIELD
    let (i, stream1) ← ring.prime.Prime.draw p stream
    let f ← moulin_core.field.Fp.reduce i
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f
    ok (cont (iter1, stream1, out1))

/-- [moulin_mpc::engine::sample::uniform]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.uniform_loop
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, stream1, out1) => engine.sample.uniform_loop.body iter1
      stream1 out1)
    (iter, stream, out)

/-- [moulin_mpc::engine::sample::uniform]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.uniform
  (draws : engine.sample.Draws) («name» : Str) (number : Std.Usize)
  (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let stream ← engine.sample.Draws.first draws «name» number
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  engine.sample.uniform_loop { start := 0#usize, «end» := count } stream out

/-- [moulin_mpc::engine::sample::big]: loop body 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.big_loop0_loop0.body
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) out
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) sums
    let i2 ← 5#usize * i
    let i3 ← i2 + l
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i3
    let i5 ← lift (UScalar.cast .U32 l)
    let i6 ← 32#u32 * i5
    let i7 ← ring.int192.I192.shl (Array.make 3#usize [ i4, 0#u64, 0#u64 ]) i6
    let i8 ← ring.int192.I192.add i1 i7
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v2 i
    let v3 := index_mut_back i8
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::sample::big]: loop 1:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.big_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (out : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (i : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  := do
  loop
    (fun (iter1, out1) => engine.sample.big_loop0_loop0.body sums i iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::sample::big]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.big_loop0.body
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      engine.sample.big_loop0_loop0 { start := 0#usize, «end» := 5#usize } sums
        out i
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::sample::big]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.big_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (out : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  := do
  loop
    (fun (iter1, out1) => engine.sample.big_loop0.body sums iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::sample::big]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.big
  (draws : engine.sample.Draws) («name» : Str) (number : Std.Usize)
  (chain : engine.params.Chain) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  := do
  let sums ← engine.sample.sums 5#usize draws «name» number chain count
  let i ← engine.sample.Chain.bias chain
  let i1 ← ring.int192.I192.negate i
  let v ← alloc.vec.from_elem ring.int192.I192.Insts.CoreCloneClone i1 count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v
  engine.sample.big_loop0 { start := 0#usize, «end» := count } sums out

/-- [moulin_mpc::engine::sample::wide]: loop body 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.sample.wide_loop.body
  (values : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) values
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v i
    let i2 ← ring.int192.I192.low_i128 i1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        v1 i
    let v2 := index_mut_back i2
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::sample::wide]: loop 0:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.sample.wide_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, out1) => engine.sample.wide_loop.body values iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::sample::wide]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.wide
  (draws : engine.sample.Draws) («name» : Str) (number : Std.Usize)
  (chain : engine.params.Chain) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  let i ← engine.sample.Chain.top chain
  let i1 ← ring.int192.I192.bits i
  massert (i1 <= 126#u32)
  let values ← engine.sample.big draws «name» number chain count
  let v ← alloc.vec.from_elem core.clone.CloneI128 0#i128 count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) v
  engine.sample.wide_loop { start := 0#usize, «end» := count } values out

/-- [moulin_mpc::engine::sample::near]:
    Source: 'moulin/mpc/src/engine/sample.rs' -/
def _root_.moulin_mpc.engine.sample.near
  (x : ring.int192.I192) (y : moulin_core.field.Fp) :
  Result ring.int192.I192
  := do
  let i ← moulin_core.field.Fp.value y
  let p ← ring.prime.FIELD
  let i1 ← ring.prime.Prime.of_big p x
  let p1 ← ring.prime.FIELD
  let i2 ← ring.prime.Prime.sub p1 i i1
  let p2 ← ring.prime.FIELD
  let i3 ← ring.prime.Prime.centre p2 i2
  let i4 ← ring.int192.I192.from_i64 i3
  ring.int192.I192.add x i4

end moulin_mpc
