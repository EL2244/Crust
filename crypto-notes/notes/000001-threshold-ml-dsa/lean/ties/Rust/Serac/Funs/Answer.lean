-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.Deposits
import Rust.Serac.Funs.Key
import Rust.Serac.Funs.Kits
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.View
import Rust.Serac.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::answer::OPEN]
    Source: 'serac/src/answer.rs' -/
@[global_simps, irreducible]
def _root_.serac.answer.OPEN : Result Std.Usize := seed_engine.prime.Six.BYTES + 32#usize

/-- [serac::answer::STACK]
    Source: 'serac/src/answer.rs' -/
@[global_simps, irreducible]
def _root_.serac.answer.STACK : Result Std.Usize := 1#usize <<< 14#i32

/-- [serac::answer::answer_bytes]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.answer_bytes (t : Std.Usize) : Result Std.Usize := do
  let i ← 6#usize * t
  let i1 ← seed_engine.wire.bytes i 49#usize
  let i2 ← 32#usize * t
  let i3 ← i1 + i2
  let i4 ← seed_engine.wire.bytes profile.NONCE 23#usize
  i3 + i4

/-- [serac::answer::residue]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.residue (x : Std.I64) : Result Std.U64 := do
  let i ← seed_engine.prime.P
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← core.num.I64.rem_euclid x i1
  ok (IScalar.hcast .U64 i2)

/-- [serac::answer::{serac::answer::Statistic}::new]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.Statistic.new_loop0.body
  (signed : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Array.index_usize signed i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← answer.residue i2
    let v1 ← alloc.vec.Vec.push v i3
    ok (cont (iter1, v1))

/-- [serac::answer::{serac::answer::Statistic}::new]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.Statistic.new_loop0
  (iter : core.ops.range.Range Std.Usize) (signed : Array Std.I32 256#usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => answer.Statistic.new_loop0.body signed iter1 v1)
    (iter, v)

/-- [serac::answer::{serac::answer::Statistic}::new]: loop body 1:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.Statistic.new_loop1.body
  (g : Std.U64) (square : Array Std.I64 128#usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Array.index_usize square i
    let i2 ← answer.residue i1
    if i = 0#usize
    then
      let i3 ← seed_engine.prime.mul i2 g
      let v1 ← alloc.vec.Vec.push v i3
      ok (cont (iter1, v1))
    else
      let g1 ← 2#u64 * g
      let i3 ← seed_engine.prime.mul i2 g1
      let v1 ← alloc.vec.Vec.push v i3
      ok (cont (iter1, v1))

/-- [serac::answer::{serac::answer::Statistic}::new]: loop 1:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.Statistic.new_loop1
  (iter : core.ops.range.Range Std.Usize) (g : Std.U64)
  (square : Array Std.I64 128#usize) (v : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => answer.Statistic.new_loop1.body g square iter1 v1)
    (iter, v)

/-- [serac::answer::{serac::answer::Statistic}::new]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.Statistic.new
  (limits : view.Limits) (c : Array Std.U32 256#usize) :
  Result answer.Statistic
  := do
  let i ← 330#u64 * 65536#u64
  let i1 ← lift (UScalar.cast .U64 limits.profile.scale)
  let i2 ← i / i1
  let i3 ← rule.GAMMA
  let b ← view.Limits.holds limits i3
  let i4 ← lift (UScalar.cast_fromBool .U64 b)
  let g ← i2 * i4
  let signed ← mldsa.ring.centred c
  let s ← lift (Array.to_slice (Array.make 1#usize [ signed ]))
  let square ← key.correlation s
  let v ←
    answer.Statistic.new_loop0 { start := 0#usize, «end» := 256#usize } signed
      (alloc.vec.Vec.new Std.U64)
  let v1 ←
    answer.Statistic.new_loop1 { start := 0#usize, «end» := deposits.GAMMA } g
      square (alloc.vec.Vec.new Std.U64)
  ok { c := v, gamma := v1 }

/-- [serac::answer::{serac::answer::Statistic}::on]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.Statistic.on_loop0.body
  (self : answer.Statistic) (u : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128)
    (answer.Statistic × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.c i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← Slice.index_usize u i
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← lift (core.num.U128.wrapping_mul i2 i4)
    let sum1 ← lift (core.num.U128.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [serac::answer::{serac::answer::Statistic}::on]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.Statistic.on_loop0
  (iter : core.ops.range.Range Std.Usize) (self : answer.Statistic)
  (u : Slice Std.U64) (sum : Std.U128) :
  Result (answer.Statistic × Std.U128)
  := do
  loop
    (fun (iter1, sum1) => answer.Statistic.on_loop0.body self u iter1 sum1)
    (iter, sum)

/-- [serac::answer::{serac::answer::Statistic}::on]: loop body 1:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.Statistic.on_loop1.body
  (self : answer.Statistic) (gamma : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.gamma i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← Slice.index_usize gamma i
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← lift (core.num.U128.wrapping_mul i2 i4)
    let sum1 ← lift (core.num.U128.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [serac::answer::{serac::answer::Statistic}::on]: loop 1:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.Statistic.on_loop1
  (iter : core.ops.range.Range Std.Usize) (self : answer.Statistic)
  (gamma : Slice Std.U64) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => answer.Statistic.on_loop1.body self gamma iter1 sum1)
    (iter, sum)

/-- [serac::answer::{serac::answer::Statistic}::on]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.Statistic.on
  (self : answer.Statistic) (u : Slice Std.U64) (gamma : Slice Std.U64) :
  Result Std.U64
  := do
  let (self1, sum) ←
    answer.Statistic.on_loop0 { start := 0#usize, «end» := 256#usize } self u
      0#u128
  let sum1 ←
    answer.Statistic.on_loop1 { start := 0#usize, «end» := deposits.GAMMA }
      self1 gamma sum
  seed_engine.prime.reduce sum1

/-- [serac::answer::{serac::answer::Statistic}::weigh]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.Statistic.weigh_loop0.body
  (self : answer.Statistic) (nonce : deposits.Both)
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.prime.Six) (answer.Statistic × seed_engine.prime.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) nonce.p i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.c i
    let s1 ← seed_engine.prime.Six.scale s i1
    let x1 ← seed_engine.prime.Six.plus x s1
    ok (cont (iter1, x1))

/-- [serac::answer::{serac::answer::Statistic}::weigh]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.Statistic.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (self : answer.Statistic)
  (nonce : deposits.Both) (x : seed_engine.prime.Six) :
  Result (answer.Statistic × seed_engine.prime.Six)
  := do
  loop
    (fun (iter1, x1) => answer.Statistic.weigh_loop0.body self nonce iter1 x1)
    (iter, x)

/-- [serac::answer::{serac::answer::Statistic}::weigh]: loop body 1:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.Statistic.weigh_loop1.body
  (self : answer.Statistic) (v : alloc.vec.Vec seed_engine.prime.Six)
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.prime.Six) seed_engine.prime.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) v i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.gamma i
    let s1 ← seed_engine.prime.Six.scale s i1
    let x1 ← seed_engine.prime.Six.plus x s1
    ok (cont (iter1, x1))

/-- [serac::answer::{serac::answer::Statistic}::weigh]: loop 1:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.Statistic.weigh_loop1
  (iter : core.ops.range.Range Std.Usize) (self : answer.Statistic)
  (v : alloc.vec.Vec seed_engine.prime.Six) (x : seed_engine.prime.Six) :
  Result seed_engine.prime.Six
  := do
  loop
    (fun (iter1, x1) => answer.Statistic.weigh_loop1.body self v iter1 x1)
    (iter, x)

/-- [serac::answer::{serac::answer::Statistic}::weigh]: loop body 2:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.Statistic.weigh_loop2.body
  (v : alloc.vec.Vec seed_engine.k.K) (v1 : alloc.vec.Vec seed_engine.k.K)
  (cells : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (y : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K)
    seed_engine.k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some a =>
    let i ← cells >>> a
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let k ←
        if a = 0#usize
        then
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            seed_engine.k.K) v 0#usize
        else
          do
          let i2 ← a - 1#usize
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            seed_engine.k.K) v1 i2
      let y1 ← seed_engine.k.K.plus y k
      ok (cont (iter1, y1))
    else ok (cont (iter1, y))

/-- [serac::answer::{serac::answer::Statistic}::weigh]: loop 2:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.Statistic.weigh_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (v1 : alloc.vec.Vec seed_engine.k.K) (y : seed_engine.k.K) (cells : Std.U64)
  :
  Result seed_engine.k.K
  := do
  loop
    (fun (iter1, y1) => answer.Statistic.weigh_loop2.body v v1 cells iter1 y1)
    (iter, y)

/-- [serac::answer::{serac::answer::Statistic}::weigh]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.Statistic.weigh
  (self : answer.Statistic) (d : Std.U64) (pool1 : deposits.Both)
  (kit : deposits.Both) (nonce : deposits.Both) :
  Result (seed_engine.prime.Six × seed_engine.k.K)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.prime.Six) kit.p 0#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.prime.Six) pool1.p deposits.GAMMA
  let s2 ← seed_engine.prime.Six.scale s1 d
  let x ← seed_engine.prime.Six.minus s s2
  let i ← kits.verdict d
  let cells ← lift (i ^^^ 1#u64)
  let (self1, x1) ←
    answer.Statistic.weigh_loop0 { start := 0#usize, «end» := 256#usize } self
      nonce x
  let x2 ←
    answer.Statistic.weigh_loop1 { start := 0#usize, «end» := deposits.GAMMA }
      self1 pool1.p x1
  let y ←
    answer.Statistic.weigh_loop2 { start := 0#usize, «end» := 64#usize }
      pool1.k kit.k seed_engine.k.K.ZERO cells
  ok (x2, y)

/-- [serac::answer::second]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.second
  (view1 : Array Std.U8 64#usize) (reply : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice view1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, reply ]))
  seed_engine.hash.digest (Rust.toStr "serac/opened") s1

/-- [serac::answer::wrap]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.wrap_loop.body
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) pad
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← Slice.index_usize bytes i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update bytes i i3
    ok (cont (iter1, s))

/-- [serac::answer::wrap]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.wrap_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => answer.wrap_loop.body pad iter1 bytes1)
    (iter, bytes)

/-- [serac::answer::wrap]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.wrap
  (limits : view.Limits) (view1 : Array Std.U8 64#usize) (l : Std.Usize)
  (key1 : seed_engine.prime.Six) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i ← answer.OPEN
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let input ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len bytes
  let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) input
  let v3 ← seed_engine.prime.Six.encode key1 v2
  let s ← lift (Array.to_slice view1)
  let i2 ← lift (UScalar.cast .U8 l)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let input1 := deref_mut_back v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) input1
  let s2 := alloc.vec.Vec.deref v4
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← seed_engine.hash.oracle (Rust.toStr "serac/answer-wrap") s3
  let (v5, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v5)
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  let i3 ← rule.WRAP
  let b ← view.Limits.holds limits i3
  let (pad1, i4) ←
    if b
    then
      let i5 := Slice.len bytes
      let v6 := deref_mut_back2 s6
      let pad2 := deref_mut_back1 v6
      ok (pad2, i5)
    else
      let v6 := deref_mut_back2 s6
      let pad2 := deref_mut_back1 v6
      ok (pad2, 0#usize)
  answer.wrap_loop { start := 0#usize, «end» := i4 } bytes pad1

/-- [serac::answer::lock]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.lock
  (view1 : Array Std.U8 64#usize) (l : Std.Usize)
  (keys : (seed_engine.prime.Six × seed_engine.k.K)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← answer.OPEN
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let input ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.NONCE
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let (s, k) := keys
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) input
  let v3 ← seed_engine.prime.Six.encode s v2
  let input1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) input1
  let v5 ← seed_engine.k.K.encode k v4
  let s1 ← lift (Array.to_slice view1)
  let i1 ← lift (UScalar.cast .U8 l)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let input2 := deref_mut_back1 v5
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) input2
  let s3 := alloc.vec.Vec.deref v6
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let s5 ← seed_engine.hash.oracle (Rust.toStr "serac/answer-lock") s4
  let (v7, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) out
  let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v7)
  let (_, s7) ← seed_engine.hash.residues s5 s6
  let v8 := deref_mut_back3 s7
  ok (deref_mut_back2 v8)

/-- [serac::answer::answer_keys]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.answer_keys
  (own : Array Std.U8 32#usize) (view1 : Array Std.U8 64#usize) (j : Std.Usize)
  :
  Result (seed_engine.prime.Six × seed_engine.k.K)
  := do
  let s ← lift (Array.to_slice view1)
  let i ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let s3 ← seed_engine.hash.prf own (Rust.toStr "serac/key-p") s2
  let (s4, _) ← seed_engine.prime.Six.draw s3
  let s5 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let s6 ← seed_engine.hash.prf own (Rust.toStr "serac/key-k") s5
  let (k, _) ← seed_engine.k.K.draw s6
  ok (s4, k)

/-- [serac::answer::stream]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.stream
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize)) (l : Std.Usize)
  (label : Str) (view1 : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  let me ← lift (UScalar.cast .U8 share.me)
  let i ← lift (UScalar.cast .U8 l)
  let tail ←
    if me < i
    then
      do
      let i1 ← lift (UScalar.cast .U8 l)
      ok (Array.make 2#usize [ me, i1 ] : Array Std.U8 2#usize)
    else
      do
      let i1 ← lift (UScalar.cast .U8 l)
      ok (Array.make 2#usize [ i1, me ] : Array Std.U8 2#usize)
  let a ← Slice.index_usize layer l
  let s ← lift (Array.to_slice share.group.kid)
  let s1 ← lift (Array.to_slice view1)
  let s2 ← lift (Array.to_slice tail)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.prf a label s3

/-- [serac::answer::pad]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.pad_loop.body
  (g : key.Group) (i : Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (view1 : Array Std.U8 64#usize) (over_p : Str) (over_k : Str)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : deposits.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both)
    deposits.Both)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done x)
  | some o2 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let s ←
      answer.stream
        {
          group := g,
          me := i,
          own := a,
          s1 := v,
          s2 := v1,
          ring := v2,
          gamma := v3,
          tag := p,
          tags := p1,
          sigmas := v4,
          origin := o,
          keys := a1
        } layer i1 over_p view1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let t ←
      answer.stream
        {
          group := g,
          me := i,
          own := a,
          s1 := v,
          s2 := v1,
          ring := v2,
          gamma := v3,
          tag := p,
          tags := p1,
          sigmas := v4,
          origin := o,
          keys := a1
        } layer i2 over_k view1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let (x1, _, _) ← deposits.Both.shift x s t (i < i3)
    ok (cont (iter1, x1))

/-- [serac::answer::pad]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.pad_loop
  (iter : core.ops.range.Range Std.Usize) (g : key.Group) (i : Std.Usize)
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (x : deposits.Both) (view1 : Array Std.U8 64#usize) (over_p : Str)
  (over_k : Str) (others : alloc.vec.Vec Std.Usize) :
  Result deposits.Both
  := do
  loop
    (fun (iter1, x1) => answer.pad_loop.body g i a v v1 v2 v3 p p1 v4 o a1
      layer view1 over_p over_k others iter1 x1)
    (iter, x)

/-- [serac::answer::pad]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.pad
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits) (signers : Std.U32) (x : deposits.Both)
  (p : (Str × Str)) (view1 : Array Std.U8 64#usize) :
  Result deposits.Both
  := do
  let (over_p, over_k) := p
  let i ← 1#u32 <<< share.me
  let i1 ← lift (~~~ i)
  let i2 ← lift (signers &&& i1)
  let others ← seed_engine.program.members i2
  let i3 ← rule.PADS
  let b ← view.Limits.holds limits i3
  let i4 ← if b
           then ok (alloc.vec.Vec.len others)
           else ok 0#usize
  answer.pad_loop { start := 0#usize, «end» := i4 } share.group share.me
    share.own share.s1 share.s2 share.ring share.gamma share.tag share.tags
    share.sigmas share.origin share.keys layer x view1 over_p over_k others

/-- [serac::answer::send_open]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.send_open
  (t : (key.Share × (Slice (Array Std.U8 32#usize)) × view.Limits))
  (names : answer.Names) (kit : items.Kit) (view1 : Array Std.U8 64#usize)
  (t1 : answer.Statistic) (d : Std.U64) (blinds : items.Blinds)
  (u : Slice Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, layer, limits) := t
  let e ← nunatak_cores.profile.Profile.small share.group.profile.cores
  let all ← deposits.weights e kit.preparers share.me
  let among ← deposits.weights e kit.signers share.me
  let s := alloc.vec.Vec.deref share.gamma
  let i ← answer.Statistic.on t1 u s
  let i1 ← seed_engine.prime.add i kit.mask
  let gap ← seed_engine.prime.sub i1 d
  let (a, i2) := names.kit
  let pool1 ←
    deposits.hands limits share.me layer a deposits.Places.Pool (kit.signers,
      kit.preparers)
  let own ←
    deposits.hands limits share.me layer a (deposits.Places.Kit i2)
      (kit.signers, kit.preparers)
  let (a1, i3) := names.nonce
  let nonce ←
    deposits.hands limits share.me layer a (deposits.Places.Nonce a1 i3)
      (kit.signers, kit.preparers)
  let hand ← answer.Statistic.weigh t1 d pool1 own nonce
  let x ← deposits.Both.zeros (1#usize, 1#usize)
  let (s1, k) := blinds
  let (i4, k1) := all
  let i5 ← seed_engine.prime.mul gap i4
  let s2 ← seed_engine.prime.Six.scale s1 i5
  let (s3, k2) := kit.screens
  let (i6, k3) := among
  let s4 ← seed_engine.prime.Six.scale s3 i6
  let s5 ← seed_engine.prime.Six.minus s2 s4
  let (s6, k4) := hand
  let s7 ← seed_engine.prime.Six.minus s5 s6
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.prime.Six) x.p 0#usize
  let a2 ← seed_engine.k.K.powers e
  let i7 ← deposits.failing kit d
  let k5 ← deposits.embed a2 i7
  let k6 ← seed_engine.k.K.times k k5
  let product ← seed_engine.k.K.times k6 k1
  let k7 ← seed_engine.k.K.times k2 k3
  let k8 ← seed_engine.k.K.plus product k7
  let k9 ← seed_engine.k.K.plus k8 k4
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) x.k 0#usize
  let _ ←
    Pair.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)
      hand
  let v := index_mut_back s7
  let v1 := index_mut_back1 k9
  let x1 ←
    answer.pad share layer limits kit.signers { p := v, k := v1 } (Rust.toStr
      "serac/open-p", Rust.toStr "serac/open-k") view1
  deposits.Both.encode x1 out

/-- [serac::answer::toward]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.toward_loop.body
  (kit : items.Kit) (signers : Slice Std.Usize) (me : Std.Usize)
  (both : (seed_engine.prime.Six × seed_engine.k.K)) (hand : deposits.Both)
  (keys : (seed_engine.prime.Six × seed_engine.k.K))
  (iter : core.ops.range.Range Std.Usize) (x : deposits.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both)
    deposits.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (s, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.prime.Six × seed_engine.k.K)) kit.factors i
    let (s1, k) := both
    let s2 ← seed_engine.prime.Six.times s s1
    let i1 ← 1#usize + i
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) hand.p i1
    let s4 ← seed_engine.prime.Six.minus s2 s3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) x.p i
    let (_, k1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.prime.Six × seed_engine.k.K)) kit.factors i
    let k2 ← seed_engine.k.K.times k1 k
    let i2 ← 63#usize + i
    let k3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) hand.k i2
    let k4 ← seed_engine.k.K.plus k2 k3
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) x.k i
    let i3 ← Slice.index_usize signers i
    if i3 = me
    then
      let v := index_mut_back s4
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.prime.Six) v i
      let (s6, k5) := keys
      let s7 ← seed_engine.prime.Six.plus s5 s6
      let v1 := index_mut_back1 k4
      let k6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.k.K) v1 i
      let k7 ← seed_engine.k.K.plus k6 k5
      let (_, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          seed_engine.prime.Six) v i
      let (_, index_mut_back3) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          seed_engine.k.K) v1 i
      let v2 := index_mut_back3 k7
      let v3 := index_mut_back2 s7
      ok (cont (iter1, { p := v3, k := v2 }))
    else
      let v := index_mut_back1 k4
      let v1 := index_mut_back s4
      ok (cont (iter1, { p := v1, k := v }))

/-- [serac::answer::toward]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.toward_loop
  (iter : core.ops.range.Range Std.Usize) (kit : items.Kit)
  (signers : Slice Std.Usize) (me : Std.Usize)
  (both : (seed_engine.prime.Six × seed_engine.k.K)) (hand : deposits.Both)
  (keys : (seed_engine.prime.Six × seed_engine.k.K)) (x : deposits.Both) :
  Result deposits.Both
  := do
  loop
    (fun (iter1, x1) => answer.toward_loop.body kit signers me both hand keys
      iter1 x1)
    (iter, x)

/-- [serac::answer::toward]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.toward
  (kit : items.Kit) (signers : Slice Std.Usize) (me : Std.Usize)
  (both : (seed_engine.prime.Six × seed_engine.k.K)) (hand : deposits.Both)
  (keys : (seed_engine.prime.Six × seed_engine.k.K)) :
  Result deposits.Both
  := do
  let i := Slice.len signers
  let i1 := Slice.len signers
  let x ← deposits.Both.zeros (i, i1)
  let i2 := Slice.len signers
  answer.toward_loop { start := 0#usize, «end» := i2 } kit signers me both hand
    keys x

/-- [serac::answer::twins]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.twins_loop.body
  (v : alloc.vec.Vec seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [serac::answer::twins]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.twins_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => answer.twins_loop.body v iter1 out1)
    (iter, out)

/-- [serac::answer::twins]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.twins
  (x : deposits.Both) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × deposits.Both)
  := do
  let i := alloc.vec.Vec.len x.k
  let i1 ← 32#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len x.k
  let out1 ← answer.twins_loop { start := 0#usize, «end» := i2 } x.k out
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) x.k
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out1
  ok (z, { x with k := v })

/-- [serac::answer::add_mask]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.add_mask_loop.body
  (mask : Slice Std.U32) (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let pad ←
      if add
      then Slice.index_usize mask i
      else do
           let i1 ← Slice.index_usize mask i
           mldsa.ring.sub 0#u32 i1
    let i1 ← Slice.index_usize values i
    let i2 ← mldsa.ring.add i1 pad
    let s ← Slice.update values i i2
    ok (cont (iter1, s))

/-- [serac::answer::add_mask]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.add_mask_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (mask : Slice Std.U32) (add : Bool) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1) => answer.add_mask_loop.body mask add iter1 values1)
    (iter, values)

/-- [serac::answer::add_mask]:
    Source: 'serac/src/answer.rs' -/
@[reducible]
def _root_.serac.answer.add_mask
  (values : Slice Std.U32) (mask : Slice Std.U32) (add : Bool) :
  Result (Slice Std.U32)
  := do
  answer.add_mask_loop { start := 0#usize, «end» := profile.NONCE } values mask
    add

/-- [serac::answer::masked]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.masked_loop.body
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits) (signers : Slice Std.Usize)
  (view1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U32) (mask : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (alloc.vec.Vec Std.U32)) ((Slice Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, mask))
  | some o1 =>
    let i ← Slice.index_usize signers o1
    if i != share.me
    then
      let i1 ← rule.PADS
      let b ← view.Limits.holds limits i1
      if b
      then
        let i2 ← Slice.index_usize signers o1
        let s ← answer.stream share layer i2 (Rust.toStr "serac/answer-mask") view1
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut mask)
        let (_, s2) ← seed_engine.hash.residues s s1
        let mask1 := deref_mut_back s2
        let s3 := alloc.vec.Vec.deref mask1
        let i3 ← Slice.index_usize signers o1
        let values1 ← answer.add_mask values s3 (share.me < i3)
        ok (cont (iter1, values1, mask1))
      else ok (cont (iter1, values, mask))
    else ok (cont (iter1, values, mask))

/-- [serac::answer::masked]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.masked_loop
  (iter : core.ops.range.Range Std.Usize) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (signers : Slice Std.Usize) (view1 : Array Std.U8 64#usize)
  (values : Slice Std.U32) (mask : alloc.vec.Vec Std.U32) :
  Result ((Slice Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, values1, mask1) => answer.masked_loop.body share layer limits
      signers view1 iter1 values1 mask1)
    (iter, values, mask)

/-- [serac::answer::masked]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.masked
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits) (signers : Slice Std.Usize)
  (view1 : Array Std.U8 64#usize) (z : Slice Std.U32) (values : Slice Std.U32)
  :
  Result (Slice Std.U32)
  := do
  let mask ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.NONCE
  let values1 ← answer.add_mask values z true
  let i := Slice.len signers
  let (values2, mask1) ←
    answer.masked_loop { start := 0#usize, «end» := i } share layer limits
      signers view1 values1 mask
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) mask1
  ok values2

/-- [serac::answer::send_answer]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.send_answer
  (t : (key.Share × (Slice (Array Std.U8 32#usize)) × view.Limits))
  (names : answer.Names) (kit : items.Kit) (view1 : Array Std.U8 64#usize)
  (reply : Slice Std.U8) (z : Slice Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec Std.U8))
  := do
  let (share, layer, limits) := t
  let shown ← deposits.Both.zeros (1#usize, 1#usize)
  let (r, shown1) ← deposits.Both.add shown reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let e ← nunatak_cores.profile.Profile.small share.group.profile.cores
    let view2 ← answer.second view1 reply
    let signers ← seed_engine.program.members kit.signers
    let all ← deposits.weights e kit.preparers share.me
    let among ← deposits.weights e kit.signers share.me
    let o ← sealed.Share.answer_keys share view2
    let keys ←
      match o with
      | none => answer.answer_keys share.own view2 share.me
      | some keys1 => ok keys1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) shown1.p 0#usize
    let (i, k) := among
    let s1 ← seed_engine.prime.Six.scale s i
    let (s2, k1) := kit.screens
    let (i1, k2) := all
    let s3 ← seed_engine.prime.Six.scale s2 i1
    let s4 ← seed_engine.prime.Six.plus s1 s3
    let k3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) shown1.k 0#usize
    let k4 ← seed_engine.k.K.times k3 k
    let k5 ← seed_engine.k.K.times k1 k2
    let k6 ← seed_engine.k.K.plus k4 k5
    let (a, i2) := names.kit
    let hand ←
      deposits.hands limits share.me layer a (deposits.Places.Kit i2)
        (kit.signers, kit.preparers)
    let s5 := alloc.vec.Vec.deref signers
    let x ← answer.toward kit s5 share.me (s4, k6) hand keys
    let x1 ←
      answer.pad share layer limits kit.signers x (Rust.toStr "serac/answer-p",
        Rust.toStr "serac/answer-k") view2
    let (last, x2) ← answer.twins x1
    let (s6, _) := keys
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) last
    let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s8 ← answer.wrap limits view2 share.me s6 s7
    let out1 ← deposits.Both.encode x2 out
    let v1 := deref_mut_back1 s8
    let last1 := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) last1
    let s9 := alloc.vec.Vec.deref v2
    ct.open_slice core.marker.CopyU8 s9
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) last1
    let s10 := alloc.vec.Vec.deref v3
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s10
    let values ← answer.lock view2 share.me keys
    let s11 := alloc.vec.Vec.deref signers
    let (v4, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) values
    let (s12, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
    let s13 ← answer.masked share layer limits s11 view2 z s12
    let _ ←
      Pair.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)
        keys
    let _ ←
      Pair.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)
        (s4, k6)
    let v5 := deref_mut_back3 s13
    let values1 := deref_mut_back2 v5
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) values1
    let s14 := alloc.vec.Vec.deref v6
    ct.open_slice core.marker.CopyU32 s14
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) values1
    let s15 := alloc.vec.Vec.deref v7
    let out3 ← seed_engine.wire.put_values out2 s15 23#usize
    ok (core.result.Result.Ok (), out3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, out)

/-- [serac::answer::opened]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.opened_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (x : deposits.Both) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both × Bool)
    (deposits.Both × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, good))
  | some j =>
    let v ← Slice.index_usize messages j
    let s := alloc.vec.Vec.deref v
    let (r, x1) ← deposits.Both.add x s
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, x1, good && b))

/-- [serac::answer::opened]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.opened_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (x : deposits.Both) (good : Bool) :
  Result (deposits.Both × Bool)
  := do
  loop
    (fun (iter1, x1, good1) => answer.opened_loop.body messages iter1 x1 good1)
    (iter, x, good)

/-- [serac::answer::opened]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.opened
  (t : answer.Statistic) (d : Std.U64) (pool1 : deposits.Both)
  (kit : deposits.Both) (nonce : deposits.Both)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let x ← deposits.Both.zeros (1#usize, 1#usize)
  let i ← answer.OPEN
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let (s, k) ← answer.Statistic.weigh t d pool1 kit nonce
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.prime.Six) x.p 0#usize
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) x.k 0#usize
  let i1 := Slice.len messages
  let v := index_mut_back1 k
  let v1 := index_mut_back s
  let (x1, good) ←
    answer.opened_loop { start := 0#usize, «end» := i1 } messages
      { p := v1, k := v } true
  if good
  then let out1 ← deposits.Both.encode x1 out
       ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::answer::add_keys]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.add_keys
  (keys : deposits.Both) (t : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × deposits.Both)
  := do
  let i := Slice.len message
  let i1 ← answer.answer_bytes t
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, keys)
  else
    let i2 ← 6#usize * t
    let i3 ← seed_engine.wire.bytes i2 49#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
        { «end» := i3 }
    deposits.Both.add keys s

/-- [serac::answer::first_keys]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.first_keys_loop.body
  (t : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (keys : deposits.Both) (good : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both × Bool)
    (deposits.Both × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, good))
  | some j =>
    let v ← Slice.index_usize messages j
    let s := alloc.vec.Vec.deref v
    let (r, keys1) ← answer.add_keys keys t s
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, keys1, good && b))

/-- [serac::answer::first_keys]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.first_keys_loop
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (keys : deposits.Both)
  (good : Bool) :
  Result (deposits.Both × Bool)
  := do
  loop
    (fun (iter1, keys1, good1) => answer.first_keys_loop.body t messages iter1
      keys1 good1)
    (iter, keys, good)

/-- [serac::answer::first_keys]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.first_keys
  (t : Std.Usize) (kit : deposits.Both)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result deposits.Both seed_engine.Abort)
  := do
  let keys ← deposits.Both.zeros (t, 0#usize)
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keys.p)
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.prime.Six) kit.p { start := 1#usize }
  let s2 ←
    core.slice.Slice.copy_from_slice seed_engine.prime.Six.Insts.CoreMarkerCopy
      s s1
  let v := deref_mut_back s2
  let (keys1, good) ←
    answer.first_keys_loop { start := 0#usize, «end» := t } t messages
      { keys with p := v } true
  if good
  then ok (core.result.Result.Ok keys1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::answer::second_keys]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.second_keys_loop.body
  (limits : view.Limits) (view1 : Array Std.U8 64#usize)
  (signers : Slice Std.Usize) (keys : deposits.Both)
  (messages : Slice (alloc.vec.Vec Std.U8)) (t : Std.Usize) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : deposits.Both) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both × Bool)
    (deposits.Both × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let v ← Slice.index_usize messages j
    let i ← 32#usize * t
    let i1 ← first + i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := first, «end» := i1 }
    let last ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i2 ← Slice.index_usize signers j
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) keys.p j
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
    let s3 ← answer.wrap limits view1 i2 s1 s2
    let last1 := deref_mut_back s3
    let s4 := alloc.vec.Vec.deref last1
    let (r, out1) ← deposits.Both.add out s4
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, out1, good && b))

/-- [serac::answer::second_keys]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.second_keys_loop
  (iter : core.ops.range.Range Std.Usize) (limits : view.Limits)
  (view1 : Array Std.U8 64#usize) (signers : Slice Std.Usize)
  (keys : deposits.Both) (messages : Slice (alloc.vec.Vec Std.U8))
  (t : Std.Usize) (first : Std.Usize) (out : deposits.Both) (good : Bool) :
  Result (deposits.Both × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => answer.second_keys_loop.body limits view1
      signers keys messages t first iter1 out1 good1)
    (iter, out, good)

/-- [serac::answer::second_keys]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.second_keys
  (limits : view.Limits) (view1 : Array Std.U8 64#usize)
  (signers : Slice Std.Usize) (kit : deposits.Both) (keys : deposits.Both)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result deposits.Both seed_engine.Abort)
  := do
  let t := Slice.len signers
  let i ← 6#usize * t
  let first ← seed_engine.wire.bytes i 49#usize
  let out ← deposits.Both.zeros (0#usize, t)
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.k)
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.k.K) kit.k { start := 63#usize }
  let s2 ←
    core.slice.Slice.copy_from_slice seed_engine.k.K.Insts.CoreMarkerCopy s s1
  let v := deref_mut_back s2
  let (out1, good) ←
    answer.second_keys_loop { start := 0#usize, «end» := t } limits view1
      signers keys messages t first { out with k := v } true
  if good
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::answer::unlock]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.unlock_loop.body
  (sent : alloc.vec.Vec Std.U32)
  (lock : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Slice.index_usize z i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sent
        i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) lock
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i4 ← mldsa.ring.sub i2 i3
    let i5 ← mldsa.ring.add i1 i4
    let s ← Slice.update z i i5
    ok (cont (iter1, s))

/-- [serac::answer::unlock]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.unlock_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.U32)
  (sent : alloc.vec.Vec Std.U32)
  (lock : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, z1) => answer.unlock_loop.body sent lock iter1 z1)
    (iter, z)

/-- [serac::answer::unlock]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.unlock
  (z : Slice Std.U32) (view1 : Array Std.U8 64#usize) (l : Std.Usize)
  (keys : (seed_engine.prime.Six × seed_engine.k.K)) (b : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32))
  := do
  let r ← seed_engine.wire.take_residues b profile.NONCE
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let lock ← answer.lock view1 l keys
    let z1 ←
      answer.unlock_loop { start := 0#usize, «end» := profile.NONCE } z val
        lock
    ok (core.result.Result.Ok (), z1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, z)

/-- [serac::answer::answered]: loop body 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop_body]
def _root_.serac.answer.answered_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (view1 : Array Std.U8 64#usize)
  (signers : alloc.vec.Vec Std.Usize) (keys : deposits.Both)
  (twins : deposits.Both) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.U32)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, good))
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers j
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) keys.p j
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) twins.k j
    let v ← Slice.index_usize messages j
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := «at» }
    let (r, s3) ← answer.unlock s view1 i (s1, k) s2
    let b ← core.result.Result.is_ok r
    let z1 := deref_mut_back s3
    ok (cont (iter1, z1, good && b))

/-- [serac::answer::answered]: loop 0:
    Source: 'serac/src/answer.rs' -/
@[rust_loop]
def _root_.serac.answer.answered_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (view1 : Array Std.U8 64#usize)
  (signers : alloc.vec.Vec Std.Usize) (z : alloc.vec.Vec Std.U32) (good : Bool)
  (keys : deposits.Both) (twins : deposits.Both) («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, z1, good1) => answer.answered_loop.body messages view1 signers
      keys twins «at» iter1 z1 good1)
    (iter, z, good)

/-- [serac::answer::answered]:
    Source: 'serac/src/answer.rs' -/
def _root_.serac.answer.answered
  (limits : view.Limits) (view1 : Array Std.U8 64#usize) (reply : Slice Std.U8)
  (signers : Std.U32) (kit : deposits.Both)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) seed_engine.Abort)
  := do
  let view2 ← answer.second view1 reply
  let signers1 ← seed_engine.program.members signers
  let t := alloc.vec.Vec.len signers1
  let z ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.NONCE
  let r ← answer.first_keys t kit messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref signers1
    let r1 ← answer.second_keys limits view2 s kit val messages
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← 6#usize * t
      let i1 ← seed_engine.wire.bytes i 49#usize
      let i2 ← 32#usize * t
      let «at» ← i1 + i2
      let (z1, good) ←
        answer.answered_loop { start := 0#usize, «end» := t } messages view2
          signers1 z true val val1 «at»
      if good
      then ok (core.result.Result.Ok z1)
      else ok (core.result.Result.Err seed_engine.Abort.Malformed)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame seed_engine.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame seed_engine.Abort)
      residual

end serac
