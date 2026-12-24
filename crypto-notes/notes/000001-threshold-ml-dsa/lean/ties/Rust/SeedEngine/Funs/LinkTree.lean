-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.AllocSrcVecMod
import Rust.SeedEngine.Funs.Hash
import Rust.SeedEngine.Funs.K
import Rust.SeedEngine.Funs.LinkPowers
import Rust.SeedEngine.Funs.ZeroizeSrcLib
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::link::tree::{impl core::clone::Clone for seed_engine::link::tree::Coins}::clone]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Coins.Insts.CoreCloneClone.clone
  (self : link.tree.Coins) : Result link.tree.Coins := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.g
  let i ← lift (core.clone.impls.CloneUsize.clone self.owner)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.parts)
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.h
  let b ← lift (core.clone.impls.CloneBool.clone self.read)
  ok { g := a, owner := i, parts := i1, h := a1, read := b }

/-- Trait implementation: [seed_engine::link::tree::{impl core::clone::Clone for seed_engine::link::tree::Coins}]
    Source: 'seed-engine/src/link/tree.rs' -/
@[reducible]
def _root_.seed_engine.link.tree.Coins.Insts.CoreCloneClone : core.clone.Clone link.tree.Coins
  := {
  clone := link.tree.Coins.Insts.CoreCloneClone.clone
}

/-- [seed_engine::link::tree::zero]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.zero (x : k.K) : Result Bool := do
  let i ← Array.index_usize x 0#usize
  let i1 ← Array.index_usize x 1#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize x 2#usize
  let i4 ← lift (i2 ||| i3)
  let i5 ← Array.index_usize x 3#usize
  let any ← lift (i4 ||| i5)
  let i6 ← core.num.U64.wrapping_neg any
  let i7 ← lift (any ||| i6)
  let i8 ← i7 >>> 63#i32
  let i9 ← ct.open core.marker.CopyU64 i8
  ok (i9 = 0#u64)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Coins}::new]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Coins.new
  (g : Array Std.U8 64#usize) (owner : Std.Usize) (read : Bool) :
  Result link.tree.Coins
  := do
  ok { g, owner, parts := 0#usize, h := g, read }

/-- [seed_engine::link::tree::{seed_engine::link::tree::Coins}::next]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Coins.next
  (self : link.tree.Coins) (listed : Slice k.K) :
  Result (k.K × link.tree.Coins)
  := do
  let part := alloc.vec.Vec.with_capacity Std.U8 64#usize
  let (b, part1) ←
    if self.read
    then
      do
      let k1 ← Slice.index_usize listed 0#usize
      let part2 ← k.K.encode k1 part
      let k2 ← Slice.index_usize listed 1#usize
      let part3 ← k.K.encode k2 part2
      ok (true, part3)
    else ok (false, part)
  let i ← self.parts + 1#usize
  let i1 ← lift (UScalar.cast .U8 self.owner)
  let i2 ← lift (UScalar.cast .U16 i)
  let number ← lift (core.num.U16.to_le_bytes i2)
  let s ← lift (Array.to_slice self.g)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s2 ← lift (Array.to_slice number)
  let s3 ← lift (Array.to_slice self.h)
  let s4 := alloc.vec.Vec.deref part1
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  let s6 ← hash.oracle (Rust.toStr "seed-engine/link") s5
  let (s7, to_slice_mut_back) ← lift (Array.to_slice_mut self.h)
  let (s8, s9) ← mldsa.keccak.Stream.squeeze s6 s7
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) part1
  let (k1, _) ← k.K.draw s8
  let a := to_slice_mut_back s9
  ok (k1, { self with parts := i, h := a, read := b })

/-- [seed_engine::link::tree::{seed_engine::link::tree::Coins}::list]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Coins.list
  (self : link.tree.Coins) (part : Array k.K 2#usize) (masks : Slice k.K)
  (c : k.K) (u : Option k.K) :
  Result (((Array k.K 2#usize) × k.K) × link.tree.Coins)
  := do
  let k1 ← Array.index_usize part 0#usize
  let k2 ← Slice.index_usize masks 0#usize
  let k3 ← k.K.plus k1 k2
  let k4 ← Array.index_usize part 1#usize
  let k5 ← Slice.index_usize masks 1#usize
  let k6 ← k.K.plus k4 k5
  let s ← lift (Array.to_slice (Array.make 2#usize [ k3, k6 ]))
  let (coin, self1) ← link.tree.Coins.next self s
  ok ((part, coin), self1)

/-- [seed_engine::link::tree::RUN]
    Source: 'seed-engine/src/link/tree.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.link.tree.RUN : Std.Usize := 64#usize

/-- [seed_engine::link::tree::up_to]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.up_to (most : Std.Usize) (n : Std.Usize) : Result Std.Usize := do
  if n < most
  then ok n
  else ok most

/-- [seed_engine::link::tree::{impl core::ops::drop::Drop for seed_engine::link::tree::Sums}::drop]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Sums.Insts.CoreOpsDropDrop.drop
  (self : link.tree.Sums) : Result link.tree.Sums := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.low
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.middle
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.high
  let w ←
    zeroize.Zeroize.Blanket.zeroize k.Wide.Insts.ZeroizeDefaultIsZeroes
      self.square
  let w1 ←
    zeroize.Zeroize.Blanket.zeroize k.Wide.Insts.ZeroizeDefaultIsZeroes
      self.end
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.left
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.right
  ok
    {
      self
        with
        low := v,
        middle := v1,
        high := v2,
        square := w,
        «end» := w1,
        left := a,
        right := a1
    }

/-- Trait implementation: [seed_engine::link::tree::{impl core::ops::drop::Drop for seed_engine::link::tree::Sums}]
    Source: 'seed-engine/src/link/tree.rs' -/
@[reducible]
def _root_.seed_engine.link.tree.Sums.Insts.CoreOpsDropDrop : core.ops.drop.Drop link.tree.Sums
  := {
  drop := link.tree.Sums.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::new]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Sums.new
  (u : Slice k.K) (bits : Std.Usize) (side : Option Std.Usize) :
  Result link.tree.Sums
  := do
  let i := Slice.len u
  let one ← link.tree.up_to bits i
  let i1 ← bits + 8#usize
  let i2 := Slice.len u
  let two ← link.tree.up_to i1 i2
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      k.K) u { «end» := one }
  let low ← link.powers.eq s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      k.K) u { start := one, «end» := two }
  let middle ← link.powers.eq s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) u { start := two }
  let high ← link.powers.eq s2
  let square ← k.Wide.Insts.CoreDefaultDefault.default
  let «end» ← k.Wide.Insts.CoreDefaultDefault.default
  let a := Array.repeat 64#usize k.K.ZERO
  let a1 := Array.repeat 64#usize k.K.ZERO
  ok { low, middle, high, side, square, «end», left := a, right := a1 }

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::later]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Sums.later (u : Slice k.K) : Result link.tree.Sums := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) u
      { start := 1#usize }
  let i ← core.num.Usize.trailing_zeros link.tree.RUN
  let i1 ← lift (UScalar.cast .Usize i)
  let k1 ← Slice.index_usize u 0#usize
  let b ← link.tree.zero k1
  let i2 ← if b
           then ok 2#usize
           else ok 0#usize
  link.tree.Sums.new s i1 (some i2)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::add]: loop body 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.Sums.add_loop0.body
  (v : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (a : Array k.K 64#usize) (b : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize)
    × (Array k.K 64#usize)) ((Array k.K 64#usize) × (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some x =>
    let i ← 4#usize * x
    let k1 ← Slice.index_usize v i
    let i1 ← 4#usize * x
    let i2 ← i1 + 2#usize
    let k2 ← Slice.index_usize v i2
    let k3 ← k.K.plus k1 k2
    let i3 ← 4#usize * x
    let i4 ← i3 + 1#usize
    let k4 ← Slice.index_usize v i4
    let i5 ← 4#usize * x
    let i6 ← i5 + 3#usize
    let k5 ← Slice.index_usize v i6
    let k6 ← k.K.plus k4 k5
    let a1 ← Array.update a x k3
    let a2 ← Array.update b x k6
    ok (cont (iter1, a1, a2))

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::add]: loop 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.Sums.add_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice k.K)
  (a : Array k.K 64#usize) (b : Array k.K 64#usize) :
  Result ((Array k.K 64#usize) × (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, a1, b1) => link.tree.Sums.add_loop0.body v iter1 a1 b1)
    (iter, a, b)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::add]: loop body 1:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.Sums.add_loop1.body
  («at» : Std.Usize) (v : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (a : Array k.K 64#usize) (b : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize)
    × (Array k.K 64#usize)) ((Array k.K 64#usize) × (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some x =>
    let i ← 4#usize * x
    let i1 ← i + «at»
    let k1 ← Slice.index_usize v i1
    let i2 ← 4#usize * x
    let i3 ← i2 + «at»
    let i4 ← i3 + 1#usize
    let k2 ← Slice.index_usize v i4
    let a1 ← Array.update a x k1
    let a2 ← Array.update b x k2
    ok (cont (iter1, a1, a2))

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::add]: loop 1:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.Sums.add_loop1
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) (v : Slice k.K)
  (a : Array k.K 64#usize) (b : Array k.K 64#usize) :
  Result ((Array k.K 64#usize) × (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, a1, b1) => link.tree.Sums.add_loop1.body «at» v iter1 a1 b1)
    (iter, a, b)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::add]: loop body 2:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.Sums.add_loop2.body
  (iter : core.ops.range.Range Std.Usize) (a : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize))
    (Array k.K 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some x =>
    let k1 ← Array.index_usize a x
    let i ← Array.index_usize k1 0#usize
    let i1 ← lift (i ^^^ 1#u64)
    let (k2, index_mut_back) ← Array.index_mut_usize a x
    let a1 ← Array.update k2 0#usize i1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::add]: loop 2:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.Sums.add_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array k.K 64#usize) :
  Result (Array k.K 64#usize)
  := do
  loop
    (fun (iter1, a1) => link.tree.Sums.add_loop2.body iter1 a1)
    (iter, a)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::add]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Sums.add
  (self : link.tree.Sums) (run1 : Std.Usize) (v : Slice k.K) :
  Result link.tree.Sums
  := do
  let i := Slice.len v
  let count ← i / 4#usize
  let i1 ← run1 % 256#usize
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) self.middle
      i1
  let i2 ← run1 / 256#usize
  let k2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) self.high
      i2
  let weight ← k.K.times k1 k2
  let (a, b) ←
    link.tree.Sums.add_loop0 { start := 0#usize, «end» := count } v self.left
      self.right
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a { «end» := count }
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) b { «end» := count }
  let s2 ← k.times_each s s1
  let a1 := index_mut_back s2
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a1 { «end» := count }
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice k.K)
      self.low { «end» := count }
  let k3 ← k.K.dot s3 s4
  let w ← k.Wide.add_product self.square k3 weight
  match self.side with
  | none => ok { self with square := w, left := a1, right := b }
  | some «at» =>
    let (a2, b1) ←
      link.tree.Sums.add_loop1 { start := 0#usize, «end» := count } «at» v a1 b
    let (s5, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a2
        { «end» := count }
    let s6 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) b1
        { «end» := count }
    let s7 ← k.times_each s5 s6
    let a3 := index_mut_back1 s7
    let a4 ← link.tree.Sums.add_loop2 { start := 0#usize, «end» := count } a3
    let s8 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a4
        { «end» := count }
    let s9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice k.K)
        self.low { «end» := count }
    let k4 ← k.K.dot s8 s9
    let w1 ← k.Wide.add_product self.end k4 weight
    ok { self with square := w, «end» := w1, left := a4, right := b1 }

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::first_part]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Sums.first_part
  (self : link.tree.Sums) (both : k.K) : Result (Array k.K 2#usize) := do
  let k1 ← k.Wide.reduce self.square
  let k2 ← k.K.plus both k1
  let k3 ← k.Wide.reduce self.square
  ok (Array.make 2#usize [ k2, k3 ])

/-- [seed_engine::link::tree::{seed_engine::link::tree::Sums}::later_part]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Sums.later_part
  (self : link.tree.Sums) (c : k.K) (u : k.K) :
  Result (Array k.K 2#usize)
  := do
  let k1 ← k.Wide.reduce self.end
  let k2 ← k.K.plus c k1
  let gap ← k.K.plus k2 k.K.ONE
  let b ← link.tree.zero u
  let gap1 ← if b
             then ok gap
             else do
                  let k3 ← k.K.inverse u
                  k.K.times gap k3
  link.tree.Sums.first_part self gap1

/-- [seed_engine::link::tree::{impl seed_engine::link::tree::Sink for seed_engine::link::tree::Sums}::word]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Sums.Insts.Seed_engineLinkTreeSink.word
  (self : link.tree.Sums) («at» : Std.Usize) (leaves : Array k.K 64#usize) :
  Result link.tree.Sums
  := do
  let s ← lift (Array.to_slice leaves)
  link.tree.Sums.add self «at» s

/-- Trait implementation: [seed_engine::link::tree::{impl seed_engine::link::tree::Sink for seed_engine::link::tree::Sums}]
    Source: 'seed-engine/src/link/tree.rs' -/
@[reducible]
def _root_.seed_engine.link.tree.Sums.Insts.Seed_engineLinkTreeSink : link.tree.Sink
  link.tree.Sums := {
  word := link.tree.Sums.Insts.Seed_engineLinkTreeSink.word
}

/-- [seed_engine::link::tree::pairs]: loop body 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.pairs_loop.body
  {N : Std.Usize} (v : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (a : Array k.K N) (b : Array k.K N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K N) ×
    (Array k.K N)) ((Array k.K N) × (Array k.K N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some n =>
    let i ← 2#usize * n
    let k1 ← Slice.index_usize v i
    let i1 ← 2#usize * n
    let i2 ← i1 + 1#usize
    let k2 ← Slice.index_usize v i2
    let a1 ← Array.update a n k1
    let a2 ← Array.update b n k2
    ok (cont (iter1, a1, a2))

/-- [seed_engine::link::tree::pairs]: loop 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.pairs_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (v : Slice k.K)
  (a : Array k.K N) (b : Array k.K N) :
  Result ((Array k.K N) × (Array k.K N))
  := do
  loop
    (fun (iter1, a1, b1) => link.tree.pairs_loop.body v iter1 a1 b1)
    (iter, a, b)

/-- [seed_engine::link::tree::pairs]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.pairs
  (N : Std.Usize) (out : Slice k.K) (v : Slice k.K) : Result (Slice k.K) := do
  let a := Array.repeat N k.K.ZERO
  let b := Array.repeat N k.K.ZERO
  let i := Slice.len out
  let (a1, b1) ← link.tree.pairs_loop { start := 0#usize, «end» := i } v a b
  let i1 := Slice.len out
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a1 { «end» := i1 }
  let i2 := Slice.len out
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) b1 { «end» := i2 }
  k.times_into out s s1

/-- [seed_engine::link::tree::bind]: loop body 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.bind_loop.body
  {N : Std.Usize} (v : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (out : Slice k.K) (d : Array k.K N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K) × (Array
    k.K N)) ((Slice k.K) × (Array k.K N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, d))
  | some x =>
    let i ← 4#usize * x
    let k1 ← Slice.index_usize v i
    let i1 ← 4#usize * x
    let i2 ← i1 + 1#usize
    let k2 ← Slice.index_usize v i2
    let i3 ← 2#usize * x
    let out1 ← Slice.update out i3 k1
    let i4 ← 2#usize * x
    let i5 ← i4 + 1#usize
    let s ← Slice.update out1 i5 k2
    let i6 ← 4#usize * x
    let k3 ← Slice.index_usize v i6
    let i7 ← 4#usize * x
    let i8 ← i7 + 2#usize
    let k4 ← Slice.index_usize v i8
    let k5 ← k.K.plus k3 k4
    let i9 ← 4#usize * x
    let i10 ← i9 + 1#usize
    let k6 ← Slice.index_usize v i10
    let i11 ← 4#usize * x
    let i12 ← i11 + 3#usize
    let k7 ← Slice.index_usize v i12
    let k8 ← k.K.plus k6 k7
    let i13 ← 2#usize * x
    let d1 ← Array.update d i13 k5
    let i14 ← 2#usize * x
    let i15 ← i14 + 1#usize
    let a ← Array.update d1 i15 k8
    ok (cont (iter1, s, a))

/-- [seed_engine::link::tree::bind]: loop 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.bind_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (out : Slice k.K)
  (v : Slice k.K) (d : Array k.K N) :
  Result ((Slice k.K) × (Array k.K N))
  := do
  loop
    (fun (iter1, out1, d1) => link.tree.bind_loop.body v iter1 out1 d1)
    (iter, out, d)

/-- [seed_engine::link::tree::bind]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.bind
  (N : Std.Usize) (out : Slice k.K) (v : Slice k.K) (s : k.K) :
  Result (Slice k.K)
  := do
  let d := Array.repeat N k.K.ZERO
  let i := Slice.len out
  let i1 ← i / 2#usize
  let (out1, d1) ←
    link.tree.bind_loop { start := 0#usize, «end» := i1 } out v d
  let i2 := Slice.len out1
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) d1 { «end» := i2 }
  k.scale_add out1 s1 s

/-- [seed_engine::link::tree::{impl core::ops::drop::Drop for seed_engine::link::tree::Layer}::drop]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Layer.Insts.CoreOpsDropDrop.drop
  (self : link.tree.Layer) : Result link.tree.Layer := do
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice k.K)
      self.v { «end» := self.len }
  let s1 ←
    Slice.Insts.ZeroizeZeroize.zeroize k.K.Insts.ZeroizeDefaultIsZeroes s
  let v := index_mut_back s1
  ok { self with v }

/-- Trait implementation: [seed_engine::link::tree::{impl core::ops::drop::Drop for seed_engine::link::tree::Layer}]
    Source: 'seed-engine/src/link/tree.rs' -/
@[reducible]
def _root_.seed_engine.link.tree.Layer.Insts.CoreOpsDropDrop : core.ops.drop.Drop link.tree.Layer
  := {
  drop := link.tree.Layer.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::room]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Layer.room (len : Std.Usize) : Result link.tree.Layer := do
  let i ← len + 4#usize
  let v ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ONE i
  ok { v, len }

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::above]: loop body 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.Layer.above_loop.body
  (v : alloc.vec.Vec k.K) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some run1 =>
    let first ← link.tree.RUN * run1
    let i1 ← link.tree.RUN * run1
    let i2 ← i - i1
    let count ← link.tree.up_to link.tree.RUN i2
    let i3 ← first + count
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K)
        v1 { start := first, «end» := i3 }
    let i4 ← 2#usize * first
    let i5 ← first + count
    let i6 ← 2#usize * i5
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice k.K) v
        { start := i4, «end» := i6 }
    let s2 ← link.tree.pairs 64#usize s s1
    let v2 := index_mut_back s2
    ok (cont (iter1, v2))

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::above]: loop 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.Layer.above_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec k.K)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, v2) => link.tree.Layer.above_loop.body v i iter1 v2)
    (iter, v1)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::above]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Layer.above
  (self : link.tree.Layer) : Result link.tree.Layer := do
  let i ← core.num.Usize.div_ceil self.len 2#usize
  let out ← link.tree.Layer.room i
  let i1 ← core.num.Usize.div_ceil out.len link.tree.RUN
  let v ←
    link.tree.Layer.above_loop { start := 0#usize, «end» := i1 } self.v 
      out.v out.len
  ok { out with v }

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::add_to]: loop body 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.Layer.add_to_loop.body
  (v : alloc.vec.Vec k.K) (groups : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : link.tree.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.tree.Sums)
    link.tree.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some run1 =>
    let first ← link.tree.RUN * run1
    let i ← link.tree.RUN * run1
    let i1 ← groups - i
    let count ← link.tree.up_to link.tree.RUN i1
    let i2 ← 4#usize * first
    let i3 ← first + count
    let i4 ← 4#usize * i3
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice k.K) v
        { start := i2, «end» := i4 }
    let sums1 ← link.tree.Sums.add sums run1 s
    ok (cont (iter1, sums1))

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::add_to]: loop 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.Layer.add_to_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec k.K)
  (sums : link.tree.Sums) (groups : Std.Usize) :
  Result link.tree.Sums
  := do
  loop
    (fun (iter1, sums1) => link.tree.Layer.add_to_loop.body v groups iter1
      sums1)
    (iter, sums)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::add_to]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Layer.add_to
  (self : link.tree.Layer) (sums : link.tree.Sums) :
  Result link.tree.Sums
  := do
  let groups ← core.num.Usize.div_ceil self.len 4#usize
  let i ← core.num.Usize.div_ceil groups link.tree.RUN
  link.tree.Layer.add_to_loop { start := 0#usize, «end» := i } self.v sums
    groups

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::fold]: loop body 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.Layer.fold_loop.body
  (s : k.K) (groups : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec k.K) (next : Option link.tree.Sums)
  (a : Array k.K 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    (Option link.tree.Sums) × (Array k.K 256#usize)) ((alloc.vec.Vec k.K) ×
    (Option link.tree.Sums)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, next))
  | some run1 =>
    let i ← 2#usize * link.tree.RUN
    let first ← i * run1
    let i1 ← 2#usize * link.tree.RUN
    let i2 ← 2#usize * link.tree.RUN
    let i3 ← i2 * run1
    let i4 ← groups - i3
    let count ← link.tree.up_to i1 i4
    let i5 ← 2#usize * count
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a { «end» := i5 }
    let i6 ← 4#usize * first
    let i7 ← first + count
    let i8 ← 4#usize * i7
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice k.K) v
        { start := i6, «end» := i8 }
    let s3 ← link.tree.bind 256#usize s1 s2 s
    let i9 ← first + count
    let i10 ← 2#usize * i9
    let (v1, a1, iter2) ←
      if i10 > groups
      then
        do
        let i11 ← 2#usize * first
        let (a2, «from») ←
          if i11 < groups
          then
            do
            let from1 ← 2#usize * groups
            let a3 := index_mut_back s3
            ok (a3, from1)
          else
            do
            let from1 ← 4#usize * first
            let a3 := index_mut_back s3
            ok (a3, from1)
        let i12 ← first + count
        let i13 ← 4#usize * i12
        let (s4, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            k.K) v { start := «from», «end» := i13 }
        let s5 ←
          Slice.Insts.ZeroizeZeroize.zeroize k.K.Insts.ZeroizeDefaultIsZeroes
            s4
        let v2 := index_mut_back1 s5
        ok (v2, a2, iter1)
      else let a2 := index_mut_back s3
           ok (v, a2, iter1)
    let i11 ← 2#usize * first
    let i12 ← first + count
    let i13 ← 2#usize * i12
    let (s4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K)
        v1 { start := i11, «end» := i13 }
    let i14 ← 2#usize * count
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a1 { «end» := i14 }
    let s6 ← core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s4 s5
    match next with
    | none => let v2 := index_mut_back1 s6
              ok (cont (iter2, v2, none, a1))
    | some sums =>
      let i15 ← 2#usize * count
      let (s7, index_mut_back2) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)) a1
          { start := i15 }
      let s8 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s7 k.K.ONE
      let a2 := index_mut_back2 s8
      let i16 ← core.num.Usize.div_ceil count 2#usize
      let i17 ← 4#usize * i16
      let s9 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a2
          { «end» := i17 }
      let sums1 ← link.tree.Sums.add sums run1 s9
      let v2 := index_mut_back1 s6
      ok (cont (iter2, v2, some sums1, a2))

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::fold]: loop 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.Layer.fold_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec k.K) (s : k.K)
  (next : Option link.tree.Sums) (groups : Std.Usize) (a : Array k.K 256#usize)
  :
  Result ((alloc.vec.Vec k.K) × (Option link.tree.Sums))
  := do
  loop
    (fun (iter1, v1, next1, a1) => link.tree.Layer.fold_loop.body s groups
      iter1 v1 next1 a1)
    (iter, v, next, a)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Layer}::fold]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Layer.fold
  (self : link.tree.Layer) (s : k.K) (next : Option link.tree.Sums) :
  Result (link.tree.Layer × (Option link.tree.Sums))
  := do
  let groups ← core.num.Usize.div_ceil self.len 4#usize
  let a := Array.repeat 256#usize k.K.ONE
  let i ← 2#usize * link.tree.RUN
  let i1 ← core.num.Usize.div_ceil groups i
  let (v, next1) ←
    link.tree.Layer.fold_loop { start := 0#usize, «end» := i1 } self.v s next
      groups a
  let i2 ← 2#usize * groups
  let i3 ← i2 + 4#usize
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K) v
      { start := i2, «end» := i3 }
  let s2 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s1 k.K.ONE
  let v1 := index_mut_back s2
  ok ({ v := v1, len := i2 }, next1)

/-- [seed_engine::link::tree::{impl seed_engine::link::tree::Sink for seed_engine::link::tree::Build}::word]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Build.Insts.Seed_engineLinkTreeSink.word
  (self : link.tree.Build) («at» : Std.Usize) (leaves : Array k.K 64#usize) :
  Result link.tree.Build
  := do
  let (l, l1) := self
  let i ← 32#usize * «at»
  let i1 ← «at» + 1#usize
  let i2 ← 32#usize * i1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K)
      l.v { start := i, «end» := i2 }
  let s1 ← lift (Array.to_slice leaves)
  let s2 ← link.tree.pairs 32#usize s s1
  let i3 ← 16#usize * «at»
  let i4 ← «at» + 1#usize
  let i5 ← 16#usize * i4
  let (s3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K)
      l1.v { start := i3, «end» := i5 }
  let v := index_mut_back s2
  let i6 ← 32#usize * «at»
  let i7 ← «at» + 1#usize
  let i8 ← 32#usize * i7
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice k.K) v
      { start := i6, «end» := i8 }
  let s5 ← link.tree.pairs 16#usize s3 s4
  let v1 := index_mut_back1 s5
  ok ({ l with v }, { l1 with v := v1 })

/-- Trait implementation: [seed_engine::link::tree::{impl seed_engine::link::tree::Sink for seed_engine::link::tree::Build}]
    Source: 'seed-engine/src/link/tree.rs' -/
@[reducible]
def _root_.seed_engine.link.tree.Build.Insts.Seed_engineLinkTreeSink : link.tree.Sink
  link.tree.Build := {
  word := link.tree.Build.Insts.Seed_engineLinkTreeSink.word
}

/-- [seed_engine::link::tree::{impl seed_engine::link::tree::Sink for seed_engine::link::tree::Bound}::word]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Bound.Insts.Seed_engineLinkTreeSink.word
  (self : link.tree.Bound) («at» : Std.Usize) (leaves : Array k.K 64#usize) :
  Result link.tree.Bound
  := do
  let (l, k1) := self
  let i ← 32#usize * «at»
  let i1 ← «at» + 1#usize
  let i2 ← 32#usize * i1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K)
      l.v { start := i, «end» := i2 }
  let s1 ← lift (Array.to_slice leaves)
  let s2 ← link.tree.bind 32#usize s s1 k1
  let v := index_mut_back s2
  ok ({ l with v }, k1)

/-- Trait implementation: [seed_engine::link::tree::{impl seed_engine::link::tree::Sink for seed_engine::link::tree::Bound}]
    Source: 'seed-engine/src/link/tree.rs' -/
@[reducible]
def _root_.seed_engine.link.tree.Bound.Insts.Seed_engineLinkTreeSink : link.tree.Sink
  link.tree.Bound := {
  word := link.tree.Bound.Insts.Seed_engineLinkTreeSink.word
}

/-- [seed_engine::link::tree::{impl core::ops::drop::Drop for seed_engine::link::tree::Prover}::drop]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Prover.Insts.CoreOpsDropDrop.drop
  (self : link.tree.Prover) : Result link.tree.Prover := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.out
  let k1 ←
    zeroize.Zeroize.Blanket.zeroize k.K.Insts.ZeroizeDefaultIsZeroes self.c
  let k2 ←
    zeroize.Zeroize.Blanket.zeroize k.K.Insts.ZeroizeDefaultIsZeroes self.both
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.u
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.s
  ok { out := v, c := k1, both := k2, u := v1, s := v2 }

/-- Trait implementation: [seed_engine::link::tree::{impl core::ops::drop::Drop for seed_engine::link::tree::Prover}]
    Source: 'seed-engine/src/link/tree.rs' -/
@[reducible]
def _root_.seed_engine.link.tree.Prover.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  link.tree.Prover := {
  drop := link.tree.Prover.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::link::tree::advance]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.advance
  (c : k.K) (part : Slice k.K) (u : k.K) (s : k.K) : Result k.K := do
  let sum ← k.Wide.Insts.CoreDefaultDefault.default
  let k1 ← Slice.index_usize part 0#usize
  let k2 ← k.K.plus u s
  let sum1 ← k.Wide.add_product sum k1 k2
  let k3 ← Slice.index_usize part 1#usize
  let k4 ← k.K.square s
  let k5 ← k.K.plus u k4
  let sum2 ← k.Wide.add_product sum1 k3 k5
  let k6 ← k.Wide.reduce sum2
  k.K.plus c k6

/-- [seed_engine::link::tree::{seed_engine::link::tree::Prover}::round]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Prover.round
  (self : link.tree.Prover) (i : Std.Usize) (sums : link.tree.Sums)
  (masks : Slice k.K) (coins : link.tree.Coins) :
  Result (k.K × link.tree.Prover × link.tree.Coins)
  := do
  let part ←
    if i = 0#usize
    then link.tree.Sums.first_part sums self.both
    else
      do
      let k1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) 
          self.u i
      link.tree.Sums.later_part sums self.c k1
  let i1 := alloc.vec.Vec.len self.out
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) masks
      { start := i1 }
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) self.u i
  let ((sent, coin), coins1) ←
    link.tree.Coins.list coins part s self.c (some k1)
  let s1 ← lift (Array.to_slice sent)
  let v ← alloc.vec.Vec.extend_from_slice k.K.Insts.CoreCloneClone self.out s1
  let s2 ← lift (Array.to_slice part)
  let k2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) self.u i
  let k3 ← link.tree.advance self.c s2 k2 coin
  let v1 ← alloc.vec.Vec.push self.s coin
  ok (coin, { self with out := v, c := k3, s := v1 }, coins1)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Prover}::rest]: loop body 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.Prover.rest_loop.body
  (masks : Slice k.K) (k1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : link.tree.Prover) (v : link.tree.Layer) (coins : link.tree.Coins)
  (sums : Option link.tree.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.tree.Prover ×
    link.tree.Layer × link.tree.Coins × (Option link.tree.Sums))
    (link.tree.Prover × link.tree.Layer × link.tree.Coins))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, v, coins))
  | some i =>
    match sums with
    | none => ok (cont (iter1, self, v, coins, none))
    | some now =>
      let (coin, self1, coins1) ← link.tree.Prover.round self i now masks coins
      let i1 ← i + 1#usize
      let (self2, sums1) ←
        if i1 < k1
        then
          do
          let i2 ← i + 1#usize
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              k.K) self1.u { start := i2 }
          let s1 ← link.tree.Sums.later s
          ok (self1, some s1)
        else ok (self1, none)
      let (v1, sums2) ← link.tree.Layer.fold v coin sums1
      ok (cont (iter1, self2, v1, coins1, sums2))

/-- [seed_engine::link::tree::{seed_engine::link::tree::Prover}::rest]: loop 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.Prover.rest_loop
  (iter : core.ops.range.Range Std.Usize) (self : link.tree.Prover)
  (v : link.tree.Layer) (masks : Slice k.K) (coins : link.tree.Coins)
  (k1 : Std.Usize) (sums : Option link.tree.Sums) :
  Result (link.tree.Prover × link.tree.Layer × link.tree.Coins)
  := do
  loop
    (fun (iter1, self1, v1, coins1, sums1) => link.tree.Prover.rest_loop.body
      masks k1 iter1 self1 v1 coins1 sums1)
    (iter, self, v, coins, sums)

/-- [seed_engine::link::tree::{seed_engine::link::tree::Prover}::rest]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Prover.rest
  (self : link.tree.Prover) (first : Std.Usize) (sums : Option link.tree.Sums)
  (v : link.tree.Layer) (masks : Slice k.K) (coins : link.tree.Coins) :
  Result (link.tree.Prover × link.tree.Layer × link.tree.Coins)
  := do
  let k1 := alloc.vec.Vec.len self.u
  let (self1, v1, coins1) ←
    link.tree.Prover.rest_loop { start := first, «end» := k1 } self v masks
      coins k1 sums
  let k2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) v1.v
      0#usize
  let k3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) v1.v
      1#usize
  let i := alloc.vec.Vec.len self1.out
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) masks { start := i }
  let ((sent, coin), coins2) ←
    link.tree.Coins.list coins1 (Array.make 2#usize [ k2, k3 ]) s self1.c none
  let s1 ← lift (Array.to_slice sent)
  let v2 ←
    alloc.vec.Vec.extend_from_slice k.K.Insts.CoreCloneClone self1.out s1
  let k4 ← Array.index_usize (Array.make 2#usize [ k2, k3 ]) 0#usize
  let k5 ← Array.index_usize (Array.make 2#usize [ k2, k3 ]) 1#usize
  let k6 ← k.K.plus k4 k5
  let k7 ← Array.index_usize (Array.make 2#usize [ k2, k3 ]) 0#usize
  let k8 ← k.K.times k6 coin
  let k9 ← k.K.plus k7 k8
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) 
      self1.s 0#usize
  let v3 := index_mut_back coin
  let (v4, v5) := core.mem.swap self1.u v3
  let v6 ← alloc.vec.Vec.clear Global v5
  let v7 ← alloc.vec.Vec.push v6 k.K.ZERO
  ok ({ out := v2, c := k9, both := k6, u := v4, s := v7 }, v1, coins2)

/-- [seed_engine::link::tree::prove]: loop body 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.prove_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (layers : alloc.vec.Vec link.tree.Layer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.tree.Layer)) (alloc.vec.Vec link.tree.Layer))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done layers)
  | some k1 =>
    let i ← k1 - 1#usize
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        link.tree.Layer) layers i
    let above ← link.tree.Layer.above l
    let layers1 ← alloc.vec.Vec.push layers above
    ok (cont (iter1, layers1))

/-- [seed_engine::link::tree::prove]: loop 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.prove_loop0
  (iter : core.ops.range.Range Std.Usize)
  (layers : alloc.vec.Vec link.tree.Layer) :
  Result (alloc.vec.Vec link.tree.Layer)
  := do
  loop
    (fun (iter1, layers1) => link.tree.prove_loop0.body iter1 layers1)
    (iter, layers)

/-- [seed_engine::link::tree::prove]: loop body 1:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.prove_loop1.body
  (depth : Std.Usize) (masks : Slice k.K)
  (iter : core.ops.range.Range Std.Usize) (coins : link.tree.Coins)
  (layers : alloc.vec.Vec link.tree.Layer) (p : link.tree.Prover) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.tree.Coins ×
    (alloc.vec.Vec link.tree.Layer) × link.tree.Prover) (link.tree.Coins ×
    (alloc.vec.Vec link.tree.Layer) × link.tree.Prover))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, layers, p))
  | some k1 =>
    let i ← depth - 2#usize
    let i1 ← i - k1
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        link.tree.Layer) layers i1
    let (p1, sums) ←
      if k1 > 0#usize
      then
        do
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            k.K) p.u { start := 1#usize }
        let i2 ← core.num.Usize.trailing_zeros link.tree.RUN
        let i3 ← lift (UScalar.cast .Usize i2)
        let first ← link.tree.Sums.new s i3 none
        let first1 ← link.tree.Layer.add_to v first
        ok (p, some first1)
      else ok (p, none)
    let (p2, v1, coins1) ← link.tree.Prover.rest p1 0#usize sums v masks coins
    let layers1 := index_mut_back v1
    let i2 ← k1 + 2#usize
    if i2 < depth
    then
      let i3 ← depth - 2#usize
      let i4 ← i3 - k1
      let layers2 ← alloc.vec.Vec.truncate Global layers1 i4
      ok (cont (iter1, coins1, layers2, p2))
    else
      let layers2 ← alloc.vec.Vec.truncate Global layers1 1#usize
      ok (cont (iter1, coins1, layers2, p2))

/-- [seed_engine::link::tree::prove]: loop 1:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.prove_loop1
  (iter : core.ops.range.Range Std.Usize) (depth : Std.Usize)
  (masks : Slice k.K) (coins : link.tree.Coins)
  (layers : alloc.vec.Vec link.tree.Layer) (p : link.tree.Prover) :
  Result (link.tree.Coins × (alloc.vec.Vec link.tree.Layer) × link.tree.Prover)
  := do
  loop
    (fun (iter1, coins1, layers1, p1) => link.tree.prove_loop1.body depth masks
      iter1 coins1 layers1 p1)
    (iter, coins, layers, p)

/-- [seed_engine::link::tree::prove]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.prove
  {A : Type} {B : Type} {L : Type} (LeavesInst : link.tree.Leaves L A B)
  (leaves : L) (a : A) (b : B) (depth : Std.Usize) (masks : Slice k.K)
  (coins : link.tree.Coins) :
  Result ((alloc.vec.Vec k.K) × link.tree.Coins)
  := do
  let words ← LeavesInst.words leaves a
  let layers := alloc.vec.Vec.with_capacity link.tree.Layer depth
  let i ← 32#usize * words
  let l ← link.tree.Layer.room i
  let i1 ← 16#usize * words
  let l1 ← link.tree.Layer.room i1
  let build ←
    LeavesInst.pour link.tree.Build.Insts.Seed_engineLinkTreeSink leaves a b
      (l, l1)
  let (l2, l3) := build
  let layers1 ← alloc.vec.Vec.push layers l2
  let layers2 ← alloc.vec.Vec.push layers1 l3
  let layers3 ←
    link.tree.prove_loop0 { start := 2#usize, «end» := depth } layers2
  let i2 ← depth + 1#usize
  let i3 ← depth * i2
  let out := alloc.vec.Vec.with_capacity k.K i3
  let i4 ← depth - 1#usize
  let l4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.tree.Layer)
      layers3 i4
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) l4.v
      0#usize
  let u := alloc.vec.Vec.with_capacity k.K depth
  let s := alloc.vec.Vec.with_capacity k.K depth
  let s1 ← alloc.vec.Vec.push s k.K.ZERO
  let i5 ← depth - 1#usize
  let (coins1, layers4, p) ←
    link.tree.prove_loop1 { start := 0#usize, «end» := i5 } depth masks coins
      layers3 { out, c, both := k.K.ZERO, u, s := s1 }
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)
      p.u { start := 1#usize }
  let first ← link.tree.Sums.new s2 4#usize none
  let first1 ←
    LeavesInst.pour link.tree.Sums.Insts.Seed_engineLinkTreeSink leaves a b
      first
  let (l5, _) ← alloc.vec.Vec.remove Global layers4 0#usize
  let (k1, p1, coins2) ← link.tree.Prover.round p 0#usize first1 masks coins1
  let i6 ← 32#usize * words
  let i7 ← 32#usize * words
  let (s3, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      k.K) l5.v { start := i7 }
  let s4 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s3 k.K.ONE
  let v := index_mut_back s4
  let bound ←
    LeavesInst.pour link.tree.Bound.Insts.Seed_engineLinkTreeSink leaves a b
      ({ v, len := i6 }, k1)
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)
      p1.u { start := 1#usize }
  let second ← link.tree.Sums.later s5
  let (l6, _) := bound
  let second1 ← link.tree.Layer.add_to l6 second
  let (p2, _, coins3) ←
    link.tree.Prover.rest p1 1#usize (some second1) l6 masks coins2
  let (v1, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault k.K) p2.out
  ok (v1, coins3)

/-- [seed_engine::link::tree::follow]: loop body 1:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.follow_loop0_loop0.body
  (listed : Slice k.K) (points : Slice k.K) (u : alloc.vec.Vec k.K)
  (iter : core.ops.range.Range Std.Usize) (coins : link.tree.Coins) (c : k.K)
  («at» : Std.Usize) (s : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.tree.Coins × k.K
    × Std.Usize × (alloc.vec.Vec k.K)) (link.tree.Coins × k.K × Std.Usize ×
    (alloc.vec.Vec k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, c, «at», s))
  | some i =>
    let i1 ← «at» + 2#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        k.K) listed { start := «at», «end» := i1 }
    let (coin, coins1) ← link.tree.Coins.next coins s1
    let i2 ← «at» + 2#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        k.K) points { start := «at», «end» := i2 }
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) u i
    let c1 ← link.tree.advance c s2 k1 coin
    let s3 ← alloc.vec.Vec.push s coin
    let at1 ← «at» + 2#usize
    ok (cont (iter1, coins1, c1, at1, s3))

/-- [seed_engine::link::tree::follow]: loop 1:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.follow_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (listed : Slice k.K)
  (points : Slice k.K) (coins : link.tree.Coins) (c : k.K)
  (u : alloc.vec.Vec k.K) («at» : Std.Usize) (s : alloc.vec.Vec k.K) :
  Result (link.tree.Coins × k.K × Std.Usize × (alloc.vec.Vec k.K))
  := do
  loop
    (fun (iter1, coins1, c1, at1, s1) => link.tree.follow_loop0_loop0.body
      listed points u iter1 coins1 c1 at1 s1)
    (iter, coins, c, «at», s)

/-- [seed_engine::link::tree::follow]: loop body 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.tree.follow_loop0.body
  (listed : Slice k.K) (points : Slice k.K)
  (iter : core.ops.range.Range Std.Usize) (coins : link.tree.Coins)
  (left : alloc.vec.Vec k.K) (right : alloc.vec.Vec k.K)
  (claims : alloc.vec.Vec k.K) (c : k.K) (u : alloc.vec.Vec k.K)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.tree.Coins ×
    (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) × k.K ×
    (alloc.vec.Vec k.K) × Std.Usize) (link.tree.Coins × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) × k.K × (alloc.vec.Vec k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, left, right, claims, c, u))
  | some k1 =>
    let i ← k1 + 1#usize
    let s := alloc.vec.Vec.with_capacity k.K i
    let s1 ← alloc.vec.Vec.push s k.K.ZERO
    let (coins1, c1, at1, s2) ←
      link.tree.follow_loop0_loop0 { start := 0#usize, «end» := k1 } listed
        points coins c u «at» s1
    let i1 ← at1 + 2#usize
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        k.K) listed { start := at1, «end» := i1 }
    let (k2, coins2) ← link.tree.Coins.next coins1 s3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) s2
        0#usize
    let k3 ← Slice.index_usize points at1
    let left1 ← alloc.vec.Vec.push left k3
    let i2 ← at1 + 1#usize
    let k4 ← Slice.index_usize points i2
    let right1 ← alloc.vec.Vec.push right k4
    let claims1 ← alloc.vec.Vec.push claims c1
    let k5 ← Slice.index_usize points at1
    let k6 ← Slice.index_usize points at1
    let i3 ← at1 + 1#usize
    let k7 ← Slice.index_usize points i3
    let k8 ← k.K.plus k6 k7
    let s4 := index_mut_back k2
    let k9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) s4
        0#usize
    let k10 ← k.K.times k8 k9
    let c2 ← k.K.plus k5 k10
    let at2 ← at1 + 2#usize
    ok (cont (iter1, coins2, left1, right1, claims1, c2, s4, at2))

/-- [seed_engine::link::tree::follow]: loop 0:
    Source: 'seed-engine/src/link/tree.rs' -/
@[rust_loop]
def _root_.seed_engine.link.tree.follow_loop0
  (iter : core.ops.range.Range Std.Usize) (listed : Slice k.K)
  (points : Slice k.K) (coins : link.tree.Coins) (left : alloc.vec.Vec k.K)
  (right : alloc.vec.Vec k.K) (claims : alloc.vec.Vec k.K) (c : k.K)
  (u : alloc.vec.Vec k.K) («at» : Std.Usize) :
  Result (link.tree.Coins × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec k.K) × k.K × (alloc.vec.Vec k.K))
  := do
  loop
    (fun (iter1, coins1, left1, right1, claims1, c1, u1, at1) =>
      link.tree.follow_loop0.body listed points iter1 coins1 left1 right1
      claims1 c1 u1 at1)
    (iter, coins, left, right, claims, c, u, «at»)

/-- [seed_engine::link::tree::follow]:
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.follow
  (root : k.K) (depth : Std.Usize) (listed : Slice k.K) (points : Slice k.K)
  (coins : link.tree.Coins) :
  Result (link.tree.Claims × link.tree.Coins)
  := do
  let left := alloc.vec.Vec.with_capacity k.K depth
  let right := alloc.vec.Vec.with_capacity k.K depth
  let claims := alloc.vec.Vec.with_capacity k.K depth
  let (coins1, left1, right1, claims1, c, u) ←
    link.tree.follow_loop0 { start := 0#usize, «end» := depth } listed points
      coins left right claims root (alloc.vec.Vec.new k.K) 0#usize
  ok ({ left := left1, right := right1, claims := claims1, last := c, u },
    coins1)

end seed_engine
