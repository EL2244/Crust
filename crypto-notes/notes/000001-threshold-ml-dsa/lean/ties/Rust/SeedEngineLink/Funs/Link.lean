-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineLink.Types
import Rust.SeedEngineLink.Models
import Rust.SeedEngineLink.Funs.Program
import Rust.Std.Extra.PowerOfTwo
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::link::Q_INVERSE]
    Source: 'seed-engine/src/link.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.link.Q_INVERSE : Std.U64 := 1732267787797143553#u64

/-- [seed_engine::link::P_INVERSE]
    Source: 'seed-engine/src/link.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.link.P_INVERSE : Std.U64 := 7497942008412795221#u64

/-- [seed_engine::link::RUN]
    Source: 'seed-engine/src/link.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.link.RUN : Std.Usize := 64#usize

/-- [seed_engine::link::MOST]
    Source: 'seed-engine/src/link.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.link.MOST : Std.Usize := program.SHORT_SUMS

/-- [seed_engine::link::HIGH]
    Source: 'seed-engine/src/link.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.link.HIGH : Result Std.U64 := do
  let i ← 1#u64 <<< 40#i32
  let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  i % i1

/-- [seed_engine::link::link]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.link (plan : program.Plan) : Result program.Link := do
  match plan.link with
  | none => fail panic
  | some link1 => ok link1

/-- [seed_engine::link::reply]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.reply
  (plan : program.Plan) (store1 : store.Store) (p : program.Place) :
  Result store.Data
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps p
  match s.public with
  | none => fail panic
  | some «public» => store.Store.public store1 «public»

/-- [seed_engine::link::wires]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.wires
  (plan : program.Plan) (p : program.Place) :
  Result (program.Wire × program.Wire)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps p
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps p
  match s.mask with
  | none => fail panic
  | some mask =>
    match s1.out with
    | none => fail panic
    | some out => ok (mask, out)

/-- [seed_engine::link::coin]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.coin
  (plan : program.Plan) (rid : Array Std.U8 64#usize) (store1 : store.Store)
  (number : Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let bytes := alloc.vec.Vec.with_capacity Std.U8 32#usize
  let l ← link.link plan
  let i ← lift (UScalar.cast .Usize number)
  let i1 ← i - 1#usize
  let p ← Array.index_usize l.coins i1
  let d ← link.reply plan store1 p
  let s ← store.Data.k d
  let k1 ← Slice.index_usize s 0#usize
  let bytes1 ← k.K.encode k1 bytes
  let s1 ← lift (Array.to_slice rid)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ number ]))
  let s3 := alloc.vec.Vec.deref bytes1
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  hash.oracle (Rust.toStr "seed-engine/coin") s4

/-- [seed_engine::link::{impl seed_engine::ext::Sink for seed_engine::link::Held}::take]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.Held.Insts.Seed_engineExtSink.take
  (self : link.Held) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result link.Held
  := do
  let i ← 16#usize * «at»
  let i1 ← 16#usize * «at»
  let i2 := Slice.len bytes
  let i3 ← i1 + i2
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self { start := i, «end» := i3 }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes
  let v := index_mut_back s1
  ok v

/-- Trait implementation: [seed_engine::link::{impl seed_engine::ext::Sink for seed_engine::link::Held}]
    Source: 'seed-engine/src/link.rs' -/
@[reducible]
def _root_.seed_engine.link.Held.Insts.Seed_engineExtSink : ext.Sink link.Held := {
  take := link.Held.Insts.Seed_engineExtSink.take
}

/-- [seed_engine::link::{seed_engine::link::Weights}::BLOCKS]
    Source: 'seed-engine/src/link.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.link.Weights.BLOCKS : Result Std.Usize := 24#usize * long.PAGE

/-- [seed_engine::link::{seed_engine::link::Weights}::new]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.Weights.new
  (coin : mldsa.keccak.Stream) :
  Result (link.Weights × mldsa.keccak.Stream)
  := do
  let key := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut key)
  let (coin1, s1) ← mldsa.keccak.Stream.squeeze coin s
  let i ← link.Weights.BLOCKS
  let i1 ← 16#usize * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 ← link.Weights.BLOCKS
  let «at» ← 16#usize * i2
  let r ← long.Reader.new keys.Long.Keccak
  let key1 := to_slice_mut_back s1
  ok ({ reader := r, key := key1, next := 0#usize, held := v, «at» }, coin1)

/-- [seed_engine::link::{seed_engine::link::Weights}::values]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.Weights.values_loop0_loop0.body
  (held : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.Usize) ((alloc.vec.Vec Std.U32) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, n))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize held i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 2#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize held i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← lift (i7 &&& 3#u32)
    let i9 ← i8 <<< 8#i32
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out n
    let i10 ← lift (i3 ||| i9)
    let out1 := index_mut_back i10
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out1
        n
    let i12 ← lift (UScalar.cast_fromBool .Usize (i11 < fp.MOD))
    let n1 ← n + i12
    ok (cont (iter1, out1, n1))

/-- [seed_engine::link::{seed_engine::link::Weights}::values]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.Weights.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (n : Std.Usize) (held : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, n1) => link.Weights.values_loop0_loop0.body held iter1
      out1 n1)
    (iter, out, n)

/-- [seed_engine::link::{seed_engine::link::Weights}::values]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.Weights.values_loop0_loop1.body
  (held : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.Usize) ((alloc.vec.Vec Std.U32) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, n))
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← 3#usize * i
    let i3 ← i2 + 3#usize
    let b ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) held { start := i1, «end» := i3 }
    let i4 ← Slice.index_usize b 0#usize
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← Slice.index_usize b 1#usize
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< 8#i32
    let i9 ← lift (i5 ||| i8)
    let i10 ← Slice.index_usize b 2#usize
    let i11 ← lift (UScalar.cast .U32 i10)
    let i12 ← lift (i11 &&& 127#u32)
    let i13 ← i12 <<< 16#i32
    let x ← lift (i9 ||| i13)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out n
    let i14 ← lift (UScalar.cast_fromBool .Usize (x < mldsa.ring.Q))
    let n1 ← n + i14
    let out1 := index_mut_back x
    ok (cont (iter1, out1, n1))

/-- [seed_engine::link::{seed_engine::link::Weights}::values]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.Weights.values_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (n : Std.Usize) (held : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, n1) => link.Weights.values_loop0_loop1.body held iter1
      out1 n1)
    (iter, out, n)

/-- [seed_engine::link::{seed_engine::link::Weights}::values]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.Weights.values_loop0.body
  (count : Std.Usize) (short : Bool) (self : link.Weights)
  (out : alloc.vec.Vec Std.U32) (n : Std.Usize) :
  Result (ControlFlow (link.Weights × (alloc.vec.Vec Std.U32) × Std.Usize)
    (link.Weights × (alloc.vec.Vec Std.U32)))
  := do
  if n < count
  then
    let v := self.held
    let i := alloc.vec.Vec.len v
    let (r, i1, h, i2) ←
      if self.at = i
      then
        do
        let i3 ← link.Weights.BLOCKS
        let (r1, h1) ←
          long.Reader.pour link.Held.Insts.Seed_engineExtSink self.reader
            self.key self.next i3 self.held
        let i4 ← link.Weights.BLOCKS
        let i5 ← self.next + i4
        ok (r1, i5, h1, 0#usize)
      else ok (self.reader, self.next, self.held, self.at)
    let held ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) h { start := i2 }
    let width ← if short
                then ok 2#usize
                else ok 3#usize
    let i3 := Slice.len held
    let i4 ← i3 / width
    let i5 ← count - n
    let here ←
      if i4 < i5
      then let i6 := Slice.len held
           i6 / width
      else count - n
    let i6 ← if short
             then ok here
             else ok 0#usize
    let (out1, n1) ←
      link.Weights.values_loop0_loop0 { start := 0#usize, «end» := i6 } out n
        held
    let i7 ← if short
             then ok 0#usize
             else ok here
    let (out2, n2) ←
      link.Weights.values_loop0_loop1 { start := 0#usize, «end» := i7 } out1 n1
        held
    let i8 ← width * here
    let i9 ← i2 + i8
    ok (cont ({ self with reader := r, next := i1, held := h, «at» := i9 },
      out2, n2))
  else ok (done (self, out))

/-- [seed_engine::link::{seed_engine::link::Weights}::values]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.Weights.values_loop0
  (self : link.Weights) (count : Std.Usize) (short : Bool)
  (out : alloc.vec.Vec Std.U32) (n : Std.Usize) :
  Result (link.Weights × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (self1, out1, n1) => link.Weights.values_loop0.body count short self1
      out1 n1)
    (self, out, n)

/-- [seed_engine::link::{seed_engine::link::Weights}::values]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.Weights.values
  (self : link.Weights) (count : Std.Usize) (short : Bool) :
  Result ((alloc.vec.Vec Std.U32) × link.Weights)
  := do
  let i ← count + 1#usize
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let (self1, out1) ← link.Weights.values_loop0 self count short out 0#usize
  let out2 ← alloc.vec.Vec.truncate Global out1 count
  ok (out2, self1)

/-- [seed_engine::link::lanes]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.lanes_loop.body
  (numbers : Slice Std.U64) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← bits * t
    let i1 ← t + 1#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) numbers { start := t, «end» := i1 }
    let s2 ← wire.copy_bits s i s1 0#usize bits
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [seed_engine::link::lanes]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (numbers : Slice Std.U64)
  (bits : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => link.lanes_loop.body numbers bits iter1 out1)
    (iter, out)

/-- [seed_engine::link::lanes]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.lanes
  (numbers : Slice Std.U64) (bits : Std.Usize) : Result store.Data := do
  let i := Slice.len numbers
  let i1 ← bits * i
  let i2 ← core.num.Usize.div_ceil i1 64#usize
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 := Slice.len numbers
  let out1 ← link.lanes_loop { start := 0#usize, «end» := i3 } numbers bits out
  ok (store.Data.Words out1)

/-- [seed_engine::link::fixed]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.fixed_loop0_loop0.body
  (chain : link.powers.Chain) (bits : Std.Usize)
  (rows : alloc.vec.Vec (Array k.K 64#usize)) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    k.K 64#usize))) (link.powers.Chain × (alloc.vec.Vec (Array k.K 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (chain, out))
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.Usize)) chain.rows i
    match o1 with
    | none => ok (cont (iter1, out))
    | some row =>
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array k.K
          64#usize)) rows row
      let k1 ← Array.index_usize a t
      let i1 ← bits * t
      let i2 ← i1 + i
      let i3 ← i2 / link.powers.LANES
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          k.K 64#usize)) out i3
      let i4 ← bits * t
      let i5 ← i4 + i
      let i6 ← i5 % link.powers.LANES
      let a2 ← Array.update a1 i6 k1
      let v := index_mut_back a2
      ok (cont (iter1, v))

/-- [seed_engine::link::fixed]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.fixed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (chain : link.powers.Chain)
  (bits : Std.Usize) (rows : alloc.vec.Vec (Array k.K 64#usize))
  (out : alloc.vec.Vec (Array k.K 64#usize)) (t : Std.Usize) :
  Result (link.powers.Chain × (alloc.vec.Vec (Array k.K 64#usize)))
  := do
  loop
    (fun (iter1, out1) => link.fixed_loop0_loop0.body chain bits rows t iter1
      out1)
    (iter, out)

/-- [seed_engine::link::fixed]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.fixed_loop0.body
  (bits : Std.Usize) (rows : alloc.vec.Vec (Array k.K 64#usize))
  (iter : core.ops.range.Range Std.Usize) (chain : link.powers.Chain)
  (out : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.powers.Chain ×
    (alloc.vec.Vec (Array k.K 64#usize))) (alloc.vec.Vec (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (chain1, out1) ←
      link.fixed_loop0_loop0 { start := 0#usize, «end» := bits } chain bits
        rows out t
    ok (cont (iter1, chain1, out1))

/-- [seed_engine::link::fixed]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.fixed_loop0
  (iter : core.ops.range.Range Std.Usize) (chain : link.powers.Chain)
  (bits : Std.Usize) (rows : alloc.vec.Vec (Array k.K 64#usize))
  (out : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (alloc.vec.Vec (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, chain1, out1) => link.fixed_loop0.body bits rows iter1 chain1
      out1)
    (iter, chain, out)

/-- [seed_engine::link::fixed]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.fixed
  (bases : Slice k.K) (weights : Slice Std.U32) :
  Result (alloc.vec.Vec (Array k.K 64#usize))
  := do
  let chain ← link.powers.Chain.new weights
  let bits := Slice.len weights
  let rows ← link.powers.Chain.room chain
  let a := Array.repeat 64#usize k.K.ZERO
  let i := Slice.len bases
  let i1 ← bits * i
  let i2 ← core.num.Usize.div_ceil i1 link.powers.LANES
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize
      k.K.Insts.CoreCloneClone) a i2
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array k.K
      64#usize)) rows 0#usize
  let i3 := Slice.len bases
  let (s, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a1 { «end» := i3 }
  let s1 ← core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s bases
  let a2 := index_mut_back1 s1
  let rows1 := index_mut_back a2
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows1)
  let s3 ← link.powers.Chain.run chain s2
  let i4 := Slice.len bases
  let rows2 := deref_mut_back s3
  link.fixed_loop0 { start := 0#usize, «end» := i4 } chain bits rows2 out

/-- [seed_engine::link::doubled]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.doubled_loop0_loop0.body
  (bits : Std.Usize) (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array k.K 64#usize)) (power : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    k.K 64#usize)) × k.K) (alloc.vec.Vec (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k1 ← k.K.plus power k.K.ONE
    let i1 ← bits * t
    let i2 ← i1 + i
    let i3 ← i2 / link.powers.LANES
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) out i3
    let i4 ← bits * t
    let i5 ← i4 + i
    let i6 ← i5 % link.powers.LANES
    let a1 ← Array.update a i6 k1
    let power1 ← k.K.square power
    let v := index_mut_back a1
    ok (cont (iter1, v, power1))

/-- [seed_engine::link::doubled]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.doubled_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize)
  (out : alloc.vec.Vec (Array k.K 64#usize)) (t : Std.Usize) (power : k.K) :
  Result (alloc.vec.Vec (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, out1, power1) => link.doubled_loop0_loop0.body bits t iter1
      out1 power1)
    (iter, out, power)

/-- [seed_engine::link::doubled]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.doubled_loop0.body
  (bases : Slice k.K) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    k.K 64#usize))) (alloc.vec.Vec (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let power ← Slice.index_usize bases t
    let out1 ←
      link.doubled_loop0_loop0 { start := 0#usize, «end» := bits } bits out t
        power
    ok (cont (iter1, out1))

/-- [seed_engine::link::doubled]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.doubled_loop0
  (iter : core.ops.range.Range Std.Usize) (bases : Slice k.K)
  (bits : Std.Usize) (out : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (alloc.vec.Vec (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, out1) => link.doubled_loop0.body bases bits iter1 out1)
    (iter, out)

/-- [seed_engine::link::doubled]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.doubled
  (bases : Slice k.K) (bits : Std.Usize) :
  Result (alloc.vec.Vec (Array k.K 64#usize))
  := do
  let a := Array.repeat 64#usize k.K.ZERO
  let i := Slice.len bases
  let i1 ← bits * i
  let i2 ← core.num.Usize.div_ceil i1 link.powers.LANES
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize
      k.K.Insts.CoreCloneClone) a i2
  let i3 := Slice.len bases
  link.doubled_loop0 { start := 0#usize, «end» := i3 } bases bits out

/-- [seed_engine::link::added]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.added_loop.body
  (v : alloc.vec.Vec program.Sums) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wire × Std.Usize × Std.Usize))) (alloc.vec.Vec (program.Wire ×
    Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        v k1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        v k1
    let out1 ← alloc.vec.Vec.push out (s.nu_bits, s1.modulus, 0#usize)
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        v k1
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        v k1
    let out2 ← alloc.vec.Vec.push out1 (s2.quotients, s3.modulus, 1#usize)
    ok (cont (iter1, out2))

/-- [seed_engine::link::added]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.added_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Sums)
  (out : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => link.added_loop.body v iter1 out1)
    (iter, out)

/-- [seed_engine::link::added]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.added
  (d : program.Dealer) :
  Result (alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  := do
  let out :=
    alloc.vec.Vec.with_capacity (program.Wire × Std.Usize × Std.Usize) 4#usize
  let i := alloc.vec.Vec.len d.sums
  link.added_loop { start := 0#usize, «end» := i } d.sums out

/-- [seed_engine::link::weights_of]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.weights_of_loop.body
  (v : alloc.vec.Vec (program.Wire × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) v i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [seed_engine::link::weights_of]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.weights_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => link.weights_of_loop.body v iter1 out1)
    (iter, out)

/-- [seed_engine::link::weights_of]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.weights_of
  (n : program.Numbers) : Result (alloc.vec.Vec Std.U32) := do
  let i := alloc.vec.Vec.len n.bits
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := alloc.vec.Vec.len n.bits
  link.weights_of_loop { start := 0#usize, «end» := i1 } n.bits out

/-- [seed_engine::link::starts]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.starts_loop0.body
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (program.Plan × (alloc.vec.Vec Std.Usize) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, out, «at»))
  | some l =>
    let out1 ← alloc.vec.Vec.push out «at»
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) plan.numbers i
    let i1 ← core.num.Usize.div_ceil n.count link.powers.LANES
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) plan.numbers i2
    let i3 := alloc.vec.Vec.len n1.bits
    let i4 ← i1 * i3
    let at1 ← «at» + i4
    ok (cont (iter1, out1, at1))

/-- [seed_engine::link::starts]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.starts_loop0
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.Usize)
  («at» : Std.Usize) :
  Result (program.Plan × (alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => link.starts_loop0.body plan v iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::link::starts]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.starts_loop1.body
  (plan : program.Plan)
  (more : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some j =>
    let out1 ← alloc.vec.Vec.push out «at»
    let (w, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let i ← program.Plan.count plan w
    let i1 ← core.num.Usize.div_ceil i link.powers.LANES
    let at1 ← «at» + i1
    ok (cont (iter1, out1, at1))

/-- [seed_engine::link::starts]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.starts_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (out : alloc.vec.Vec Std.Usize) («at» : Std.Usize)
  (more : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => link.starts_loop1.body plan more iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::link::starts]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.starts
  (plan : program.Plan) (d : program.Dealer) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len d.numbers
  let i1 ← i + 5#usize
  let out := alloc.vec.Vec.with_capacity Std.Usize i1
  let more ← link.added d
  let i2 := alloc.vec.Vec.len d.numbers
  let (plan1, out1, «at») ←
    link.starts_loop0 { start := 0#usize, «end» := i2 } plan d.numbers out
      0#usize
  let i3 := alloc.vec.Vec.len more
  let (out2, at1) ←
    link.starts_loop1 { start := 0#usize, «end» := i3 } plan1 out1 «at» more
  alloc.vec.Vec.push out2 at1

/-- [seed_engine::link::masks]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.masks_loop.body
  (bits : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← bits >>> a
    let i1 ← lift (i &&& 1#u64)
    let i2 ← core.num.U64.wrapping_neg i1
    let a1 ← Array.update out a i2
    ok (cont (iter1, a1))

/-- [seed_engine::link::masks]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.masks_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U64)
  (out : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, out1) => link.masks_loop.body bits iter1 out1)
    (iter, out)

/-- [seed_engine::link::masks]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.masks
  (bits : Std.U64) (out : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  let out1 ←
    link.masks_loop { start := 0#usize, «end» := link.powers.LANES } bits out
  let (a, black_box_back) ← core.hint.black_box out1
  ok (black_box_back a)

/-- [seed_engine::link::put_leaves]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.put_leaves_loop.body
  (factors : Array k.K 64#usize) (mask : Array Std.U64 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize))
    (Array k.K 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let k1 ← Array.index_usize factors a
    let mask1 ← Array.index_usize mask a
    let i ← Array.index_usize k1 0#usize
    let i1 ← lift (i &&& mask1)
    let i2 ← lift (i1 ^^^ 1#u64)
    let i3 ← Array.index_usize k1 1#usize
    let i4 ← lift (i3 &&& mask1)
    let i5 ← Array.index_usize k1 2#usize
    let i6 ← lift (i5 &&& mask1)
    let i7 ← Array.index_usize k1 3#usize
    let i8 ← lift (i7 &&& mask1)
    let a1 ←
      Array.update out a (Array.make 4#usize [ i2, i4, i6, i8 ] : Array Std.U64
        4#usize)
    ok (cont (iter1, a1))

/-- [seed_engine::link::put_leaves]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.put_leaves_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array k.K 64#usize)
  (factors : Array k.K 64#usize) (mask : Array Std.U64 64#usize) :
  Result (Array k.K 64#usize)
  := do
  loop
    (fun (iter1, out1) => link.put_leaves_loop.body factors mask iter1 out1)
    (iter, out)

/-- [seed_engine::link::put_leaves]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.put_leaves
  (out : Array k.K 64#usize) (factors : Array k.K 64#usize) (bits : Std.U64) :
  Result (Array k.K 64#usize)
  := do
  let mask := Array.repeat 64#usize 0#u64
  let mask1 ← link.masks bits mask
  link.put_leaves_loop { start := 0#usize, «end» := link.powers.LANES } out
    factors mask1

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0_loop0.body
  {S : Type} (treeSinkInst : link.tree.Sink S) (store1 : store.Store)
  («at» : alloc.vec.Vec Std.Usize) (l : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (chain : link.powers.Chain)
  (words : Std.Usize) (rows : alloc.vec.Vec (Array k.K 64#usize))
  (word : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sink : S)
  (leaves : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × S × (Array k.K
    64#usize)) (S × (Array k.K 64#usize) × link.powers.Chain))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sink, leaves, chain))
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.Usize)) chain.rows i
    let leaves1 ←
      match o1 with
      | none => ok (Array.repeat 64#usize k.K.ONE)
      | some row =>
        do
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array k.K
            64#usize)) rows row
        let (w, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (program.Wire × Std.U32)) v i
        let d ← store.Store.value store1 w
        let s ← store.Data.words d
        let i1 ← Slice.index_usize s word
        link.put_leaves leaves a i1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «at» l
    let i2 ← i * words
    let i3 ← i1 + i2
    let i4 ← i3 + word
    let sink1 ← treeSinkInst.word sink i4 leaves1
    ok (cont (iter1, sink1, leaves1))

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0_loop0
  {S : Type} (treeSinkInst : link.tree.Sink S)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (sink : S)
  («at» : alloc.vec.Vec Std.Usize) (leaves : Array k.K 64#usize)
  (l : Std.Usize) (v : alloc.vec.Vec (program.Wire × Std.U32))
  (chain : link.powers.Chain) (words : Std.Usize)
  (rows : alloc.vec.Vec (Array k.K 64#usize)) (word : Std.Usize) :
  Result (S × (Array k.K 64#usize) × link.powers.Chain)
  := do
  loop
    (fun (iter1, sink1, leaves1) =>
      link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0_loop0.body
      treeSinkInst store1 «at» l v chain words rows word iter1 sink1 leaves1)
    (iter, sink, leaves)

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0.body
  {S : Type} (treeSinkInst : link.tree.Sink S)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array k.K 64#usize)))
  (store1 : store.Store) (v1 : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.Usize) (l : Std.Usize)
  (v2 : alloc.vec.Vec (program.Wire × Std.U32)) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sink : S)
  (leaves : Array k.K 64#usize) (chain : link.powers.Chain)
  (rows : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × S × (Array k.K
    64#usize) × link.powers.Chain × (alloc.vec.Vec (Array k.K 64#usize))) (S ×
    (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sink, leaves))
  | some word =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        l
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array k.K 64#usize))) v i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) v3 word
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) rows 0#usize
    let rows1 := index_mut_back a
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows1)
    let s1 ← link.powers.Chain.run chain s
    let i1 := alloc.vec.Vec.len v2
    let rows2 := deref_mut_back s1
    let (sink1, leaves1, chain1) ←
      link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0_loop0
        treeSinkInst { start := 0#usize, «end» := i1 } store1 sink «at» leaves
        l v2 chain words rows2 word
    ok (cont (iter1, sink1, leaves1, chain1, rows2))

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0
  {S : Type} (treeSinkInst : link.tree.Sink S)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array k.K 64#usize)))
  (store1 : store.Store) (sink : S) (v1 : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.Usize) (leaves : Array k.K 64#usize)
  (l : Std.Usize) (v2 : alloc.vec.Vec (program.Wire × Std.U32))
  (chain : link.powers.Chain) (words : Std.Usize)
  (rows : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (S × (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, sink1, leaves1, chain1, rows1) =>
      link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0.body
      treeSinkInst v store1 v1 «at» l v2 words iter1 sink1 leaves1 chain1
      rows1)
    (iter, sink, leaves, chain, rows)

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0.body
  {S : Type} (treeSinkInst : link.tree.Sink S)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array k.K 64#usize)))
  (plan : program.Plan) (store1 : store.Store) (v1 : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sink : S) (leaves : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × S × (Array k.K
    64#usize)) (S × (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sink, leaves))
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        l
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) plan.numbers i
    let v2 ← link.weights_of n
    let s := alloc.vec.Vec.deref v2
    let chain ← link.powers.Chain.new s
    let words ← core.num.Usize.div_ceil n.count link.powers.LANES
    let rows ← link.powers.Chain.room chain
    let (sink1, leaves1) ←
      link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0_loop0
        treeSinkInst { start := 0#usize, «end» := words } v store1 sink v1 «at»
        leaves l n.bits chain words rows
    ok (cont (iter1, sink1, leaves1))

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0
  {S : Type} (treeSinkInst : link.tree.Sink S)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array k.K 64#usize)))
  (plan : program.Plan) (store1 : store.Store) (sink : S)
  (v1 : alloc.vec.Vec Std.Usize) («at» : alloc.vec.Vec Std.Usize)
  (leaves : Array k.K 64#usize) :
  Result (S × (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, sink1, leaves1) =>
      link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0.body
      treeSinkInst v plan store1 v1 «at» iter1 sink1 leaves1)
    (iter, sink, leaves)

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop body 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1_loop0.body
  {S : Type} (treeSinkInst : link.tree.Sink S) (v : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.Usize) (j : Std.Usize) (bits : Slice Std.U64)
  (factors : alloc.vec.Vec (Array k.K 64#usize))
  (iter : core.ops.range.Range Std.Usize) (sink : S)
  (leaves : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × S × (Array k.K
    64#usize)) (S × (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sink, leaves))
  | some word =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) factors word
    let i ← Slice.index_usize bits word
    let leaves1 ← link.put_leaves leaves a i
    let i1 := alloc.vec.Vec.len v
    let i2 ← i1 + j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «at» i2
    let i4 ← i3 + word
    let sink1 ← treeSinkInst.word sink i4 leaves1
    ok (cont (iter1, sink1, leaves1))

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1_loop0
  {S : Type} (treeSinkInst : link.tree.Sink S)
  (iter : core.ops.range.Range Std.Usize) (sink : S)
  (v : alloc.vec.Vec Std.Usize) («at» : alloc.vec.Vec Std.Usize)
  (leaves : Array k.K 64#usize) (j : Std.Usize) (bits : Slice Std.U64)
  (factors : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (S × (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, sink1, leaves1) =>
      link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1_loop0.body
      treeSinkInst v «at» j bits factors iter1 sink1 leaves1)
    (iter, sink, leaves)

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop body 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1.body
  {S : Type} (treeSinkInst : link.tree.Sink S)
  (v : alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K 64#usize)) 2#usize))
  (store1 : store.Store) (v1 : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.Usize)
  (more : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (sink : S)
  (leaves : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × S × (Array k.K
    64#usize)) S)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sink)
  | some j =>
    let (w, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let d ← store.Store.value store1 w
    let bits ← store.Data.words d
    let (_, i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec (Array k.K 64#usize)) 2#usize)) v i
    let (_, _, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let factors ← Array.index_usize a i1
    let i2 := Slice.len bits
    let (sink1, leaves1) ←
      link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1_loop0
        treeSinkInst { start := 0#usize, «end» := i2 } sink v1 «at» leaves j
        bits factors
    ok (cont (iter1, sink1, leaves1))

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]: loop 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1
  {S : Type} (treeSinkInst : link.tree.Sink S)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K 64#usize)) 2#usize))
  (store1 : store.Store) (sink : S) (v1 : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.Usize) (leaves : Array k.K 64#usize)
  (more : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) :
  Result S
  := do
  loop
    (fun (iter1, sink1, leaves1) =>
      link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1.body
      treeSinkInst v store1 v1 «at» more iter1 sink1 leaves1)
    (iter, sink, leaves)

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::pour]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour
  {S : Type} (treeSinkInst : link.tree.Sink S) (self : link.Powers)
  (plan : program.Plan) (store1 : store.Store) (sink : S) :
  Result S
  := do
  let l ← link.link plan
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Dealer)
      l.dealers self.dealer
  let «at» ← link.starts plan d
  let leaves := Array.repeat 64#usize k.K.ONE
  let i := alloc.vec.Vec.len d.numbers
  let (sink1, leaves1) ←
    link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop0
      treeSinkInst { start := 0#usize, «end» := i } self.bases plan store1 sink
      d.numbers «at» leaves
  let more ← link.added d
  let i1 := alloc.vec.Vec.len more
  link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour_loop1 treeSinkInst
    { start := 0#usize, «end» := i1 } self.fixed store1 sink1 d.numbers «at»
    leaves1 more

/-- [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}::words]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.words
  (self : link.Powers) (plan : program.Plan) : Result Std.Usize := do
  let l ← link.link plan
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Dealer)
      l.dealers self.dealer
  let v ← link.starts plan d
  let i := alloc.vec.Vec.len d.numbers
  let i1 := alloc.vec.Vec.len d.sums
  let i2 ← 2#usize * i1
  let i3 ← i + i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i3

/-- Trait implementation: [seed_engine::link::{impl seed_engine::link::tree::Leaves<seed_engine::program::Plan, seed_engine::store::Store> for seed_engine::link::Powers}]
    Source: 'seed-engine/src/link.rs' -/
@[reducible]
def _root_.seed_engine.link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore : link.tree.Leaves
  link.Powers program.Plan store.Store := {
  words := link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.words
  pour := fun {S : Type} (treeSinkInst : link.tree.Sink S) =>
    link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore.pour treeSinkInst
}

/-- [seed_engine::link::{impl core::clone::Clone for seed_engine::link::Low}::clone]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.Low.Insts.CoreCloneClone.clone
  (self : link.Low) : Result link.Low := do
  let a ←
    core.array.CloneArray.clone (core.clone.CloneArray 64#usize
      core.clone.CloneU64) self
  ok a

/-- Trait implementation: [seed_engine::link::{impl core::clone::Clone for seed_engine::link::Low}]
    Source: 'seed-engine/src/link.rs' -/
@[reducible]
def _root_.seed_engine.link.Low.Insts.CoreCloneClone : core.clone.Clone link.Low := {
  clone := link.Low.Insts.CoreCloneClone.clone
}

/-- [seed_engine::link::{impl core::ops::drop::Drop for seed_engine::link::Last}::drop]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.Last.Insts.CoreOpsDropDrop.drop
  (self : link.Last) : Result link.Last := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.Wide.Insts.ZeroizeDefaultIsZeroes) self.sum
  ok { self with sum := v }

/-- Trait implementation: [seed_engine::link::{impl core::ops::drop::Drop for seed_engine::link::Last}]
    Source: 'seed-engine/src/link.rs' -/
@[reducible]
def _root_.seed_engine.link.Last.Insts.CoreOpsDropDrop : core.ops.drop.Drop link.Last := {
  drop := link.Last.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::link::DEEP]
    Source: 'seed-engine/src/link.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.link.DEEP : Std.Usize := 16#usize

/-- [seed_engine::link::squared]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.squared (v : alloc.vec.Vec k.K) : Result (alloc.vec.Vec k.K) := do
  let i := alloc.vec.Vec.len v
  let out ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 := alloc.vec.Vec.deref v
  let s2 ← k.square_into s s1
  ok (deref_mut_back s2)

/-- [seed_engine::link::lasts]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.lasts_loop0.body
  (iter : core.ops.range.Range Std.Usize) (roots1 : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done roots1)
  | some _ => let roots2 ← link.squared roots1
              ok (cont (iter1, roots2))

/-- [seed_engine::link::lasts]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.lasts_loop0
  (iter : core.ops.range.Range Std.Usize) (roots1 : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, roots2) => link.lasts_loop0.body iter1 roots2)
    (iter, roots1)

/-- [seed_engine::link::lasts]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.lasts_loop1.body
  (u : Slice k.K) (roots1 : alloc.vec.Vec k.K) (six : alloc.vec.Vec k.K)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some c =>
    let i ← c * link.powers.LANES
    let i1 ← c + 1#usize
    let i2 ← i1 * link.powers.LANES
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K)
        all { start := i, «end» := i2 }
    let s1 := alloc.vec.Vec.deref six
    let i3 := Slice.len u
    let i4 ← i3 + c
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) roots1 i4
    let s2 ← k.scale_add s s1 k1
    let all1 := index_mut_back s2
    ok (cont (iter1, all1))

/-- [seed_engine::link::lasts]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.lasts_loop1
  (iter : core.ops.range.Range Std.Usize) (u : Slice k.K)
  (roots1 : alloc.vec.Vec k.K) (six : alloc.vec.Vec k.K)
  (all : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, all1) => link.lasts_loop1.body u roots1 six iter1 all1)
    (iter, all)

/-- [seed_engine::link::lasts]: loop body 5:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.lasts_loop2_loop0_loop0_loop0.body
  (all : alloc.vec.Vec k.K) (c : Std.Usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (low : alloc.vec.Vec link.Low) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Low)) (alloc.vec.Vec link.Low))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some i =>
    let i1 ← c * link.powers.LANES
    let i2 ← i1 + a
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) all i2
    let i3 ← Array.index_usize k1 i
    let (l, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice link.Low)
        low c
    let (a1, index_mut_back1) ← Array.index_mut_usize l i
    let a2 ← Array.update a1 a i3
    let a3 := index_mut_back1 a2
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [seed_engine::link::lasts]: loop 5:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.lasts_loop2_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec k.K)
  (low : alloc.vec.Vec link.Low) (c : Std.Usize) (a : Std.Usize) :
  Result (alloc.vec.Vec link.Low)
  := do
  loop
    (fun (iter1, low1) => link.lasts_loop2_loop0_loop0_loop0.body all c a iter1
      low1)
    (iter, low)

/-- [seed_engine::link::lasts]: loop body 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.lasts_loop2_loop0_loop0.body
  (all : alloc.vec.Vec k.K) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (low : alloc.vec.Vec link.Low) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Low)) (alloc.vec.Vec link.Low))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some a =>
    let low1 ←
      link.lasts_loop2_loop0_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        all low c a
    ok (cont (iter1, low1))

/-- [seed_engine::link::lasts]: loop 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.lasts_loop2_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec k.K)
  (low : alloc.vec.Vec link.Low) (c : Std.Usize) :
  Result (alloc.vec.Vec link.Low)
  := do
  loop
    (fun (iter1, low1) => link.lasts_loop2_loop0_loop0.body all c iter1 low1)
    (iter, low)

/-- [seed_engine::link::lasts]: loop body 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.lasts_loop2_loop0.body
  (all : alloc.vec.Vec k.K) (iter : core.ops.range.Range Std.Usize)
  (low : alloc.vec.Vec link.Low) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Low)) (alloc.vec.Vec link.Low))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some c =>
    let low1 ←
      link.lasts_loop2_loop0_loop0
        { start := 0#usize, «end» := link.powers.LANES } all low c
    ok (cont (iter1, low1))

/-- [seed_engine::link::lasts]: loop 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.lasts_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec k.K)
  (low : alloc.vec.Vec link.Low) :
  Result (alloc.vec.Vec link.Low)
  := do
  loop
    (fun (iter1, low1) => link.lasts_loop2_loop0.body all iter1 low1)
    (iter, low)

/-- [seed_engine::link::lasts]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.lasts_loop2.body
  (i : Std.Usize) (slots : Std.Usize) (most : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec link.Last)
  (all : alloc.vec.Vec k.K) (middle : alloc.vec.Vec k.K)
  (high : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Last) × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) × (alloc.vec.Vec
    k.K)) (alloc.vec.Vec link.Last))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let a := Array.repeat 64#usize 0#u64
    let a1 := Array.repeat 4#usize a
    let low ← alloc.vec.from_elem link.Low.Insts.CoreCloneClone a1 i
    let low1 ← link.lasts_loop2_loop0 { start := 0#usize, «end» := i } all low
    let v ← alloc.vec.CloneVec.clone k.K.Insts.CoreCloneClone middle
    let v1 ← alloc.vec.CloneVec.clone k.K.Insts.CoreCloneClone high
    let w ← k.Wide.Insts.CoreDefaultDefault.default
    let v2 ← alloc.vec.from_elem k.Wide.Insts.CoreCloneClone w slots
    let out1 ←
      alloc.vec.Vec.push out
        ({ low := low1, middle := v, high := v1, sum := v2 } : link.Last)
    if k1 < most
    then
      let all1 ← link.squared all
      let middle1 ← link.squared middle
      let high1 ← link.squared high
      ok (cont (iter1, out1, all1, middle1, high1))
    else ok (cont (iter1, out1, all, middle, high))

/-- [seed_engine::link::lasts]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.lasts_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (slots : Std.Usize)
  (most : Std.Usize) (out : alloc.vec.Vec link.Last) (all : alloc.vec.Vec k.K)
  (middle : alloc.vec.Vec k.K) (high : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec link.Last)
  := do
  loop
    (fun (iter1, out1, all1, middle1, high1) => link.lasts_loop2.body i slots
      most iter1 out1 all1 middle1 high1)
    (iter, out, all, middle, high)

/-- [seed_engine::link::lasts]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.lasts
  (e : small.Small) (slots : Std.Usize) (u : Slice k.K) (most : Std.Usize) :
  Result (alloc.vec.Vec link.Last)
  := do
  let roots1 ← alloc.slice.Slice.to_vec k.K.Insts.CoreCloneClone u
  let i := Slice.len u
  let cut ← if i < 14#usize
            then ok (Slice.len u)
            else ok 14#usize
  let a ← k.K.powers e
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a { «end» := e.m }
  let roots2 ←
    alloc.vec.Vec.extend_from_slice k.K.Insts.CoreCloneClone roots1 s
  let i1 ← 256#usize - most
  let i2 ← i1 % 256#usize
  let roots3 ← link.lasts_loop0 { start := 0#usize, «end» := i2 } roots2
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice k.K)
      roots3 { «end» := 6#usize }
  let six ← link.powers.eq s1
  let i3 ← e.m * link.powers.LANES
  let all ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i3
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice k.K) roots3
      { start := 6#usize, «end» := cut }
  let middle ← link.powers.eq s2
  let i4 := Slice.len u
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice k.K) roots3
      { start := cut, «end» := i4 }
  let high ← link.powers.eq s3
  let all1 ←
    link.lasts_loop1 { start := 0#usize, «end» := e.m } u roots3 six all
  let i5 ← most + 1#usize
  let out ←
    link.lasts_loop2 { start := 0#usize, «end» := i5 } e.m slots most
      (alloc.vec.Vec.new link.Last) all1 middle high
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s5 ← lift (core.slice.Slice.reverse s4)
  ok (deref_mut_back s5)

/-- [seed_engine::link::total]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.total_loop.body
  (lasts : Slice link.Last) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let k2 ← k.K.square out
    let i := Slice.len lasts
    let i1 ← i - 1#usize
    let i2 ← i1 - k1
    let l ← Slice.index_usize lasts i2
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.Wide) 
        l.sum slot
    let k3 ← k.Wide.reduce w
    let out1 ← k.K.plus k2 k3
    ok (cont (iter1, out1))

/-- [seed_engine::link::total]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.total_loop
  (iter : core.ops.range.Range Std.Usize) (lasts : Slice link.Last)
  (slot : Std.Usize) (out : k.K) :
  Result k.K
  := do
  loop
    (fun (iter1, out1) => link.total_loop.body lasts slot iter1 out1)
    (iter, out)

/-- [seed_engine::link::total]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.total (lasts : Slice link.Last) (slot : Std.Usize) : Result k.K := do
  let i := Slice.len lasts
  link.total_loop { start := 0#usize, «end» := i } lasts slot k.K.ZERO

/-- [seed_engine::link::plain]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.plain_loop.body
  (v : alloc.vec.Vec (program.Wire × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (all : Std.U32) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Bool)
    (Std.U32 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, good))
  | some i =>
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) v i
    let b ← core.num.U32.is_power_of_two i1
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) v i
    let all1 ← lift (all ||| i2)
    ok (cont (iter1, all1, good && b))

/-- [seed_engine::link::plain]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.plain_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (all : Std.U32) (good : Bool) :
  Result (Std.U32 × Bool)
  := do
  loop
    (fun (iter1, all1, good1) => link.plain_loop.body v iter1 all1 good1)
    (iter, all, good)

/-- [seed_engine::link::plain]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.plain (n : program.Numbers) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len n.bits
  let (all, good) ←
    link.plain_loop { start := 0#usize, «end» := i } n.bits 0#u32 true
  if good
  then
    if all > 0#u32
    then
      let i1 ← core.num.U32.ilog2 all
      let i2 ← lift (UScalar.cast .Usize i1)
      ok (some i2)
    else ok none
  else ok none

/-- [seed_engine::link::weighed]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.weighed_loop0.body
  {M : Std.Usize} (planes : Slice Std.U64) (w : Std.Usize) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (mask : Array (Array Std.U64 64#usize) M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    64#usize) M)) (Array (Array Std.U64 64#usize) M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask)
  | some c =>
    let i ← c * words
    let i1 ← i + w
    let i2 ← Slice.index_usize planes i1
    let (a, index_mut_back) ← Array.index_mut_usize mask c
    let a1 ← link.masks i2 a
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [seed_engine::link::weighed]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.weighed_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) (w : Std.Usize) (words : Std.Usize)
  (mask : Array (Array Std.U64 64#usize) M) :
  Result (Array (Array Std.U64 64#usize) M)
  := do
  loop
    (fun (iter1, mask1) => link.weighed_loop0.body planes w words iter1 mask1)
    (iter, mask)

/-- [seed_engine::link::weighed]: loop body 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.weighed_loop1_loop0_loop0.body
  {M : Std.Usize} (mask : Array (Array Std.U64 64#usize) M)
  (low : Slice link.Low) (a : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let l ← Slice.index_usize low c
    let _ ← Array.index_usize l i
    let l1 ← Slice.index_usize low c
    let a1 ← Array.index_usize l1 i
    let i1 ← Array.index_usize a1 a
    let a2 ← Array.index_usize mask c
    let i2 ← Array.index_usize a2 a
    let i3 ← lift (i1 &&& i2)
    let i4 ← Array.index_usize sum i
    let i5 ← lift (i4 ^^^ i3)
    let a3 ← Array.update sum i i5
    ok (cont (iter1, a3))

/-- [seed_engine::link::weighed]: loop 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.weighed_loop1_loop0_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (mask : Array (Array Std.U64 64#usize) M) (low : Slice link.Low)
  (a : Std.Usize) (sum : Array Std.U64 4#usize) (c : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, sum1) => link.weighed_loop1_loop0_loop0.body mask low a c
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::link::weighed]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.weighed_loop1_loop0.body
  {M : Std.Usize} (mask : Array (Array Std.U64 64#usize) M)
  (low : Slice link.Low) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let sum1 ←
      link.weighed_loop1_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        mask low a sum c
    ok (cont (iter1, sum1))

/-- [seed_engine::link::weighed]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.weighed_loop1_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (mask : Array (Array Std.U64 64#usize) M) (low : Slice link.Low)
  (a : Std.Usize) (sum : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, sum1) => link.weighed_loop1_loop0.body mask low a iter1 sum1)
    (iter, sum)

/-- [seed_engine::link::weighed]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.weighed_loop1.body
  {M : Std.Usize} (mask : Array (Array Std.U64 64#usize) M)
  (low : Slice link.Low) (iter : core.ops.range.Range Std.Usize)
  (points : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize))
    (Array k.K 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some a =>
    let sum := Array.repeat 4#usize 0#u64
    let sum1 ←
      link.weighed_loop1_loop0 { start := 0#usize, «end» := M } mask low a sum
    let a1 ← Array.update points a sum1
    ok (cont (iter1, a1))

/-- [seed_engine::link::weighed]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.weighed_loop1
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (mask : Array (Array Std.U64 64#usize) M) (points : Array k.K 64#usize)
  (low : Slice link.Low) :
  Result (Array k.K 64#usize)
  := do
  loop
    (fun (iter1, points1) => link.weighed_loop1.body mask low iter1 points1)
    (iter, points)

/-- [seed_engine::link::weighed]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.weighed
  (M : Std.Usize) (low : Slice link.Low) (factors : Array k.K 64#usize)
  (planes : Slice Std.U64) (w : Std.Usize) :
  Result k.K
  := do
  let i := Slice.len planes
  let words ← i / M
  let a := Array.repeat 64#usize 0#u64
  let mask := Array.repeat M a
  let points := Array.repeat 64#usize k.K.ZERO
  let low1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      link.Low) low { «end» := M }
  let mask1 ←
    link.weighed_loop0 { start := 0#usize, «end» := M } planes w words mask
  let points1 ←
    link.weighed_loop1 { start := 0#usize, «end» := link.powers.LANES } mask1
      points low1
  let s ← lift (Array.to_slice points1)
  let s1 ← lift (Array.to_slice factors)
  k.K.dot s s1

/-- [seed_engine::link::{seed_engine::link::Last}::add]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.Last.add
  (self : link.Last) (p : (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (factors : Array k.K 64#usize) (planes : Slice Std.U64) (w : Std.Usize) :
  Result link.Last
  := do
  let (m, slot) := p
  let sum ←
    match m.val with
    | 2 =>
      let s := alloc.vec.Vec.deref self.low
      link.weighed 2#usize s factors planes w
    | 4 =>
      let s := alloc.vec.Vec.deref self.low
      link.weighed 4#usize s factors planes w
    | _ =>
      let s := alloc.vec.Vec.deref self.low
      link.weighed 8#usize s factors planes w
  let (w1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.Wide)
      self.sum slot
  let i ← «at» % 256#usize
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) self.middle
      i
  let i1 ← «at» / 256#usize
  let k2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) self.high
      i1
  let k3 ← k.K.times k1 k2
  let w2 ← k.Wide.add_product w1 sum k3
  let v := index_mut_back w2
  ok { self with sum := v }

/-- [seed_engine::link::{seed_engine::link::State}::start]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.start_loop0_loop0_loop0.body
  (store1 : store.Store) (i : Std.Usize) (w : program.Wire)
  (iter : core.ops.range.Range Std.Usize) (n : Array Std.U64 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    20#usize)) (Array Std.U64 20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some t =>
    let d ← store.Store.value store1 w
    let s ← store.Data.residues d
    let nu ← Slice.index_usize s t
    let nu1 ← if i = 0#usize
              then link.preimage nu
              else ok nu
    let i1 ← lift (UScalar.cast .U64 nu1)
    let a ← Array.update n t i1
    ok (cont (iter1, a))

/-- [seed_engine::link::{seed_engine::link::State}::start]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.start_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (i : Std.Usize) (w : program.Wire) (n : Array Std.U64 20#usize) :
  Result (Array Std.U64 20#usize)
  := do
  loop
    (fun (iter1, n1) => link.State.start_loop0_loop0_loop0.body store1 i w
      iter1 n1)
    (iter, n)

/-- [seed_engine::link::{seed_engine::link::State}::start]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.start_loop0_loop0.body
  (dealers : alloc.vec.Vec program.Dealer) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done store1)
  | some k1 =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p
    let sums ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        d.sums k1
    let n := Array.repeat 20#usize 0#u64
    let m ← Array.index_usize program.MODULI sums.modulus
    let n1 ←
      link.State.start_loop0_loop0_loop0 { start := 0#usize, «end» := m.sums }
        store1 sums.modulus sums.nu n
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) n1
        { «end» := m.sums }
    let d1 ← link.lanes s m.bits
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.values sums.nu_bits
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) n1
    let v := index_mut_back d1
    ok (cont (iter1, { store1 with values := v }))

/-- [seed_engine::link::{seed_engine::link::State}::start]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.start_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (dealers : alloc.vec.Vec program.Dealer) (p : Std.Usize) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2) => link.State.start_loop0_loop0.body dealers p iter1
      store2)
    (iter, store1)

/-- [seed_engine::link::{seed_engine::link::State}::start]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.start_loop0.body
  (me : Std.Usize) (dealers : alloc.vec.Vec program.Dealer)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done store1)
  | some p =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p
    let i ←
      if d.owner = me
      then
        do
        let d1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Dealer) dealers p
        ok (alloc.vec.Vec.len d1.sums)
      else ok 0#usize
    let store2 ←
      link.State.start_loop0_loop0 { start := 0#usize, «end» := i } store1
        dealers p
    ok (cont (iter1, store2))

/-- [seed_engine::link::{seed_engine::link::State}::start]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.start_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (store1 : store.Store) (dealers : alloc.vec.Vec program.Dealer) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2) => link.State.start_loop0.body me dealers iter1
      store2)
    (iter, store1)

/-- [seed_engine::link::{seed_engine::link::State}::start]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.start
  (plan : program.Plan) (me : Std.Usize) (store1 : store.Store)
  (without : Std.U64) :
  Result (link.State × store.Store)
  := do
  let l ← link.link plan
  let i := alloc.vec.Vec.len l.dealers
  let store2 ←
    link.State.start_loop0 { start := 0#usize, «end» := i } me store1 l.dealers
  let i1 := alloc.vec.Vec.len plan.factors
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      (core.clone.CloneallocvecVec core.clone.CloneU32)) (alloc.vec.Vec.new
      (alloc.vec.Vec Std.U32)) i1
  ok
    ({
       weights := (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U32))),
       factors := v,
       without,
       powers := none
     }, store2)

/-- [seed_engine::link::{seed_engine::link::State}::weigh]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.weigh_loop0_loop0.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i3 : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : Array link.Weights 2#usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array link.Weights
    2#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ((Array link.Weights
    2#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (r, sums))
  | some _ =>
    let (w, index_mut_back) ← Array.index_mut_usize r m
    let i4 ←
      program.Plan.tied
        {
          terms := t,
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i,
          own_wires := i1,
          link := o,
          weighed := i2,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } i3
    let (v11, w1) ← link.Weights.values w i4 (m = 1#usize)
    let sums1 ← alloc.vec.Vec.push sums v11
    let a := index_mut_back w1
    ok (cont (iter1, a, sums1))

/-- [seed_engine::link::{seed_engine::link::State}::weigh]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.weigh_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (r : Array link.Weights 2#usize) (i3 : Std.Usize) (m : Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((Array link.Weights 2#usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)))
  := do
  loop
    (fun (iter1, r1, sums1) => link.State.weigh_loop0_loop0.body t p v v1 v2 v3
      v4 v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 i3 m iter1 r1 sums1)
    (iter, r, sums)

/-- [seed_engine::link::{seed_engine::link::State}::weigh]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.weigh_loop0.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (rid : Array Std.U8 64#usize) (store1 : store.Store)
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (keys1 : mldsa.keccak.Stream) (r : Array link.Weights 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.State ×
    mldsa.keccak.Stream × (Array link.Weights 2#usize)) link.State)
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done self)
  | some i3 =>
    let i4 ← rule.TIE_WEIGHTS
    let b2 ← rule.off self.without i4
    let (keys2, r1) ←
      if b2
      then
        do
        let keys3 ←
          link.coin
            {
              terms := t,
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i,
              own_wires := i1,
              link := o,
              weighed := i2,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            } rid store1 1#u8
        let (w, keys4) ← link.Weights.new keys3
        let (w1, keys5) ← link.Weights.new keys4
        ok (keys5, (Array.make 2#usize [ w, w1 ] : Array link.Weights 2#usize))
      else ok (keys1, r)
    let m ←
      program.Plan.modulus
        {
          terms := t,
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i,
          own_wires := i1,
          link := o,
          weighed := i2,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } i3
    let sums := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) link.MOST
    let m1 ← Array.index_usize program.MODULI m
    let (r2, sums1) ←
      link.State.weigh_loop0_loop0 { start := 0#usize, «end» := m1.sums } t p v
        v1 v2 v3 v4 v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 r1 i3 m sums
    let v11 ← alloc.vec.Vec.push self.weights sums1
    ok (cont (iter1, { self with weights := v11 }, keys2, r2))

/-- [seed_engine::link::{seed_engine::link::State}::weigh]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (rid : Array Std.U8 64#usize) (store1 : store.Store)
  (keys1 : mldsa.keccak.Stream) (r : Array link.Weights 2#usize) :
  Result link.State
  := do
  loop
    (fun (iter1, self1, keys2, r1) => link.State.weigh_loop0.body t p v v1 v2
      v3 v4 v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 rid store1 iter1 self1
      keys2 r1)
    (iter, self, keys1, r)

/-- [seed_engine::link::{seed_engine::link::State}::weigh]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.weigh
  (self : link.State) (plan : program.Plan) (rid : Array Std.U8 64#usize)
  (store1 : store.Store) :
  Result link.State
  := do
  let keys1 ← link.coin plan rid store1 1#u8
  let (w, keys2) ← link.Weights.new keys1
  let (w1, keys3) ← link.Weights.new keys2
  let i := alloc.vec.Vec.len plan.ties
  link.State.weigh_loop0 { start := 0#usize, «end» := i } self plan.terms
    plan.parties plan.nodes plan.steps plan.publics plan.lines plan.regions
    plan.ties plan.numbers plan.factors plan.factors_ready plan.own_wires
    plan.link plan.weighed plan.folds plan.run plan.checks plan.covered
    plan.rounds plan.firm plan.seals rid store1 keys3
    (Array.make 2#usize [ w, w1 ])

/-- [seed_engine::link::{seed_engine::link::State}::complete]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.complete_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec Std.Usize) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some t =>
    if good
    then
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U32))) v slot
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v2 t
      let i := alloc.vec.Vec.len v3
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v1 slot
      ok (cont (iter1, i = i1))
    else ok (cont (iter1, false))

/-- [seed_engine::link::{seed_engine::link::State}::complete]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.complete_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec Std.Usize) (good : Bool) (slot : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => link.State.complete_loop0_loop0.body v v1 slot iter1
      good1)
    (iter, good)

/-- [seed_engine::link::{seed_engine::link::State}::complete]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.complete_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some slot =>
    let i := alloc.vec.Vec.len v
    let b : Bool ←
      if slot < i
      then
        do
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (alloc.vec.Vec Std.U32))) v slot
        let i1 := alloc.vec.Vec.len v2
        let m ← Array.index_usize program.MODULI 0#usize
        ok (i1 = m.sums)
      else ok false
    let m ← Array.index_usize program.MODULI 0#usize
    let good1 ←
      link.State.complete_loop0_loop0 { start := 0#usize, «end» := m.sums } v
        v1 (good && b) slot
    ok (cont (iter1, good1))

/-- [seed_engine::link::{seed_engine::link::State}::complete]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.complete_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => link.State.complete_loop0.body v v1 iter1 good1)
    (iter, good)

/-- [seed_engine::link::{seed_engine::link::State}::complete]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.complete
  (self : link.State) (plan : program.Plan) : Result Bool := do
  let i := alloc.vec.Vec.len self.factors
  let i1 := alloc.vec.Vec.len plan.factors
  let good : Bool ←
    if i >= i1
    then
      let i2 := alloc.vec.Vec.len self.weights
      let i3 := alloc.vec.Vec.len plan.ties
      ok (i2 = i3)
    else ok false
  let i2 := alloc.vec.Vec.len plan.factors
  link.State.complete_loop0 { start := 0#usize, «end» := i2 } self.factors
    plan.factors good

/-- [seed_engine::link::{seed_engine::link::State}::exponents]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.exponents_loop0_loop0.body
  (a : Std.U32) (i : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 64#usize) 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    64#usize) 20#usize)) (Array (Array Std.U32 64#usize) 20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i1 ←
      if i = 0#usize
      then
        do
        let a1 ← Array.index_usize out t
        let i2 ← Array.index_usize a1 l
        mldsa.ring.mul i2 a
      else
        do
        let a1 ← Array.index_usize out t
        let i2 ← Array.index_usize a1 l
        fp.mul i2 a
    let (a1, index_mut_back) ← Array.index_mut_usize out t
    let a2 ← Array.update a1 l i1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [seed_engine::link::{seed_engine::link::State}::exponents]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.exponents_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Std.U32) (i : Std.Usize)
  (out : Array (Array Std.U32 64#usize) 20#usize) (t : Std.Usize) :
  Result (Array (Array Std.U32 64#usize) 20#usize)
  := do
  loop
    (fun (iter1, out1) => link.State.exponents_loop0_loop0.body a i t iter1
      out1)
    (iter, out)

/-- [seed_engine::link::{seed_engine::link::State}::exponents]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.exponents_loop0.body
  (self : link.State) (i : Std.Usize) (first : Std.Usize) (here : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (f : program.Factors)
  (out : Array (Array Std.U32 64#usize) 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Factors ×
    (Array (Array Std.U32 64#usize) 20#usize)) (Array (Array Std.U32 64#usize)
    20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    match f with
    | program.Factors.Direct tie a =>
      let (a1, index_mut_back) ← Array.index_mut_usize out t
      let (s, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a1
          { «end» := here }
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U32))) self.weights tie
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v t
      let i1 ← first + here
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v1 { start := first, «end» := i1 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
      let (i2, a2) ←
        if a != 1#u32
        then let a3 := index_mut_back1 s2
             ok (link.powers.LANES, a3)
        else let a3 := index_mut_back1 s2
             ok (0#usize, a3)
      let a3 := index_mut_back a2
      let out1 ←
        link.State.exponents_loop0_loop0 { start := 0#usize, «end» := i2 } a i
          a3 t
      ok (cont (iter1, program.Factors.Direct tie a, out1))
    | program.Factors.Given slot =>
      let (a, index_mut_back) ← Array.index_mut_usize out t
      let (s, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a
          { «end» := here }
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U32))) self.factors slot
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v t
      let i1 ← first + here
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v1 { start := first, «end» := i1 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
      let a1 := index_mut_back1 s2
      let a2 := index_mut_back a1
      ok (cont (iter1, f, a2))

/-- [seed_engine::link::{seed_engine::link::State}::exponents]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.exponents_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (f : program.Factors) (i : Std.Usize)
  (out : Array (Array Std.U32 64#usize) 20#usize) (first : Std.Usize)
  (here : Std.Usize) :
  Result (Array (Array Std.U32 64#usize) 20#usize)
  := do
  loop
    (fun (iter1, f1, out1) => link.State.exponents_loop0.body self i first here
      iter1 f1 out1)
    (iter, f, out)

/-- [seed_engine::link::{seed_engine::link::State}::exponents]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.exponents
  (self : link.State) (n : program.Numbers) (word : Std.Usize) :
  Result (Array (Array Std.U32 64#usize) 20#usize)
  := do
  let a := Array.repeat 64#usize 0#u32
  let out := Array.repeat 20#usize a
  let first ← word * link.powers.LANES
  let i ← n.count - first
  let here ←
    if i < link.powers.LANES
    then n.count - first
    else ok link.powers.LANES
  let m ← Array.index_usize program.MODULI n.modulus
  link.State.exponents_loop0 { start := 0#usize, «end» := m.sums } self
    n.factors n.modulus out first here

/-- [seed_engine::link::{seed_engine::link::State}::bases]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.bases_loop0_loop0.body
  (self : link.State) (a : Std.U32) (i : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (scaled : alloc.vec.Vec Std.U32)
  (tie : program.Tie) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × program.Tie) (link.State × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, scaled))
  | some l =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U32))) self.weights tie
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v t
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 l
    if i = 0#usize
    then
      let i1 ← mldsa.ring.mul x a
      let scaled1 ← alloc.vec.Vec.push scaled i1
      ok (cont (iter1, scaled1, tie))
    else
      let i1 ← fp.mul x a
      let scaled1 ← alloc.vec.Vec.push scaled i1
      ok (cont (iter1, scaled1, tie))

/-- [seed_engine::link::{seed_engine::link::State}::bases]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.bases_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State) (a : Std.U32)
  (i : Std.Usize) (scaled : alloc.vec.Vec Std.U32) (t : Std.Usize)
  (tie : program.Tie) :
  Result (link.State × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, scaled1, tie1) => link.State.bases_loop0_loop0.body self a i t
      iter1 scaled1 tie1)
    (iter, scaled, tie)

/-- [seed_engine::link::{seed_engine::link::State}::bases]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.bases_loop0.body
  (i : Std.Usize) (tables : link.powers.Tables) («from» : Std.Usize)
  («end» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : link.State) (f : program.Factors) (out : Slice (Array k.K 64#usize))
  (scaled : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.State ×
    program.Factors × (Slice (Array k.K 64#usize)) × (alloc.vec.Vec Std.U32))
    (Slice (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    match f with
    | program.Factors.Direct tie a =>
      match a with
      | 1#uscalar =>
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (alloc.vec.Vec Std.U32))) self.weights tie
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v t
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U32) v1 { start := «from», «end» }
        let out1 ← link.powers.Tables.apply tables t s out
        ok (cont (iter1, self, program.Factors.Direct tie 1#u32, out1, scaled))
      | _ =>
        let scaled1 ← alloc.vec.Vec.clear Global scaled
        let (self1, scaled2) ←
          link.State.bases_loop0_loop0 { start := «from», «end» } self a i
            scaled1 t tie
        let s := alloc.vec.Vec.deref scaled2
        let out1 ← link.powers.Tables.apply tables t s out
        ok (cont (iter1, self1, f, out1, scaled2))
    | program.Factors.Given slot =>
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U32))) self.factors slot
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v t
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v1 { start := «from», «end» }
      let out1 ← link.powers.Tables.apply tables t s out
      ok (cont (iter1, self, f, out1, scaled))

/-- [seed_engine::link::{seed_engine::link::State}::bases]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.bases_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (f : program.Factors) (i : Std.Usize) (tables : link.powers.Tables)
  (out : Slice (Array k.K 64#usize)) («from» : Std.Usize)
  (scaled : alloc.vec.Vec Std.U32) («end» : Std.Usize) :
  Result (Slice (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, self1, f1, out1, scaled1) => link.State.bases_loop0.body i
      tables «from» «end» iter1 self1 f1 out1 scaled1)
    (iter, self, f, out, scaled)

/-- [seed_engine::link::{seed_engine::link::State}::bases]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.bases
  (self : link.State) (n : program.Numbers) (tables : link.powers.Tables)
  (first : Std.Usize) (out : Slice (Array k.K 64#usize)) :
  Result (Slice (Array k.K 64#usize))
  := do
  let «from» ← first * link.powers.LANES
  let i ← n.count - «from»
  let i1 := Slice.len out
  let i2 ← link.powers.LANES * i1
  let «end» ←
    if i < i2
    then ok n.count
    else do
         let i3 := Slice.len out
         let i4 ← link.powers.LANES * i3
         «from» + i4
  let m ← Array.index_usize program.MODULI n.modulus
  link.State.bases_loop0 { start := 0#usize, «end» := m.sums } self n.factors
    n.modulus tables out «from» (alloc.vec.Vec.new Std.U32) «end»

/-- [seed_engine::link::weighed_sum]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.weighed_sum_loop.body
  (factors : Array Std.U32 64#usize) (v : Array Std.U64 64#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some a =>
    let i ← Array.index_usize factors a
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← Array.index_usize v a
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i1 i4)
    let sum1 ← lift (core.num.U64.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [seed_engine::link::weighed_sum]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.weighed_sum_loop
  (iter : core.ops.range.Range Std.Usize) (factors : Array Std.U32 64#usize)
  (v : Array Std.U64 64#usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => link.weighed_sum_loop.body factors v iter1 sum1)
    (iter, sum)

/-- [seed_engine::link::weighed_sum]:
    Source: 'seed-engine/src/link.rs' -/
@[reducible]
def _root_.seed_engine.link.weighed_sum
  (first : Std.U64) (factors : Array Std.U32 64#usize)
  (v : Array Std.U64 64#usize) :
  Result Std.U64
  := do
  link.weighed_sum_loop { start := 0#usize, «end» := link.powers.LANES }
    factors v first

/-- [seed_engine::link::add_masked]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.add_masked_loop.body
  (weight : Std.U64) (mask : Array Std.U64 64#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let i ← Array.index_usize v a
    let i1 ← Array.index_usize mask a
    let i2 ← lift (weight &&& i1)
    let i3 ← lift (core.num.U64.wrapping_add i i2)
    let a1 ← Array.update v a i3
    ok (cont (iter1, a1))

/-- [seed_engine::link::add_masked]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.add_masked_loop
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 64#usize)
  (weight : Std.U64) (mask : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, v1) => link.add_masked_loop.body weight mask iter1 v1)
    (iter, v)

/-- [seed_engine::link::add_masked]:
    Source: 'seed-engine/src/link.rs' -/
@[reducible]
def _root_.seed_engine.link.add_masked
  (v : Array Std.U64 64#usize) (weight : Std.U64)
  (mask : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  link.add_masked_loop { start := 0#usize, «end» := link.powers.LANES } v
    weight mask

/-- [seed_engine::link::numbers]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.numbers_loop.body
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (store1 : store.Store)
  (word : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : Array Std.U64 64#usize) (mask : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize) × (Array Std.U64 64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) v i
    let d ← store.Store.value store1 w
    let s ← store.Data.words d
    let i1 ← Slice.index_usize s word
    let mask1 ← link.masks i1 mask
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) v i
    let i3 ← lift (UScalar.cast .U64 i2)
    let v2 ← link.add_masked v1 i3 mask1
    ok (cont (iter1, v2, mask1))

/-- [seed_engine::link::numbers]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.numbers_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (store1 : store.Store)
  (word : Std.Usize) (v1 : Array Std.U64 64#usize)
  (mask : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, v2, mask1) => link.numbers_loop.body v store1 word iter1 v2
      mask1)
    (iter, v1, mask)

/-- [seed_engine::link::numbers]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.numbers
  (n : program.Numbers) (store1 : store.Store) (word : Std.Usize) :
  Result (Array Std.U64 64#usize)
  := do
  let v := Array.repeat 64#usize 0#u64
  let mask := Array.repeat 64#usize 0#u64
  let i := alloc.vec.Vec.len n.bits
  link.numbers_loop { start := 0#usize, «end» := i } n.bits store1 word v mask

/-- [seed_engine::link::{seed_engine::link::State}::totals]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.totals_loop0_loop0_loop0.body
  (v : Array Std.U64 64#usize)
  (factors : Array (Array Std.U32 64#usize) 20#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U64 2#usize) 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    2#usize) 20#usize)) (Array (Array Std.U64 2#usize) 20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some t =>
    let a ← Array.index_usize z t
    let i ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize factors t
    let sum ← link.weighed_sum i a1 v
    let i1 ← 1#u64 <<< 40#i32
    let i2 ← i1 - 1#u64
    let i3 ← lift (sum &&& i2)
    let a2 ← Array.index_usize z t
    let i4 ← Array.index_usize a2 1#usize
    let i5 ← sum >>> 40#i32
    let i6 ← lift (core.num.U64.wrapping_add i4 i5)
    let a3 ←
      Array.update z t (Array.make 2#usize [ i3, i6 ] : Array Std.U64 2#usize)
    ok (cont (iter1, a3))

/-- [seed_engine::link::{seed_engine::link::State}::totals]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.totals_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U64 2#usize) 20#usize) (v : Array Std.U64 64#usize)
  (factors : Array (Array Std.U32 64#usize) 20#usize) :
  Result (Array (Array Std.U64 2#usize) 20#usize)
  := do
  loop
    (fun (iter1, z1) => link.State.totals_loop0_loop0_loop0.body v factors
      iter1 z1)
    (iter, z)

/-- [seed_engine::link::{seed_engine::link::State}::totals]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.totals_loop0_loop0.body
  (self : link.State) (modulus : Std.Usize) (store1 : store.Store)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec (program.Wire × Std.U32))
  (f : program.Factors) (i2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U64 2#usize) 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    2#usize) 20#usize)) (Array (Array Std.U64 2#usize) 20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some word =>
    let v1 ←
      link.numbers
        { owner := i, count := i1, bits := v, factors := f, modulus := i2 }
        store1 word
    let factors ←
      link.State.exponents self
        { owner := i, count := i1, bits := v, factors := f, modulus := i2 }
        word
    let m ← Array.index_usize program.MODULI modulus
    let z1 ←
      link.State.totals_loop0_loop0_loop0 { start := 0#usize, «end» := m.sums }
        z v1 factors
    ok (cont (iter1, z1))

/-- [seed_engine::link::{seed_engine::link::State}::totals]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.totals_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (modulus : Std.Usize) (store1 : store.Store)
  (z : Array (Array Std.U64 2#usize) 20#usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (f : program.Factors)
  (i2 : Std.Usize) :
  Result (Array (Array Std.U64 2#usize) 20#usize)
  := do
  loop
    (fun (iter1, z1) => link.State.totals_loop0_loop0.body self modulus store1
      i i1 v f i2 iter1 z1)
    (iter, z)

/-- [seed_engine::link::{seed_engine::link::State}::totals]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.totals_loop0.body
  (self : link.State) (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (modulus : Std.Usize) (store1 : store.Store)
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U64 2#usize) 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    2#usize) 20#usize)) (Array (Array Std.U64 2#usize) 20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) plan.numbers i
    let i1 ←
      if n.modulus = modulus
      then core.num.Usize.div_ceil n.count link.powers.LANES
      else ok 0#usize
    let z1 ←
      link.State.totals_loop0_loop0 { start := 0#usize, «end» := i1 } self
        modulus store1 z n.owner n.count n.bits n.factors n.modulus
    ok (cont (iter1, z1))

/-- [seed_engine::link::{seed_engine::link::State}::totals]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.totals_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize) (modulus : Std.Usize)
  (store1 : store.Store) (z : Array (Array Std.U64 2#usize) 20#usize) :
  Result (Array (Array Std.U64 2#usize) 20#usize)
  := do
  loop
    (fun (iter1, z1) => link.State.totals_loop0.body self plan v modulus store1
      iter1 z1)
    (iter, z)

/-- [seed_engine::link::{seed_engine::link::State}::totals]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.totals
  (self : link.State) (plan : program.Plan) (d : program.Dealer)
  (modulus : Std.Usize) (store1 : store.Store) :
  Result (Array (Array Std.U64 2#usize) 20#usize)
  := do
  let a := Array.repeat 2#usize 0#u64
  let z := Array.repeat 20#usize a
  let i := alloc.vec.Vec.len d.numbers
  link.State.totals_loop0 { start := 0#usize, «end» := i } self plan 
    d.numbers modulus store1 z

/-- [seed_engine::link::{seed_engine::link::State}::sums]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.sums_loop0_loop0_loop0.body
  (store1 : store.Store) (i : Std.Usize) (w : program.Wire) (i1 : Std.U32)
  (z : Array (Array Std.U64 2#usize) 20#usize)
  (iter : core.ops.range.Range Std.Usize) (e : alloc.vec.Vec Std.U32)
  (k1 : Array Std.U64 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (Array Std.U64 20#usize)) ((alloc.vec.Vec Std.U32) × (Array
    Std.U64 20#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, k1))
  | some t =>
    let d ← store.Store.value store1 w
    let s ← store.Data.residues d
    let nu ← Slice.index_usize s t
    let a ← Array.index_usize z t
    let i2 ← Array.index_usize a 1#usize
    let i3 ← i2 <<< 40#i32
    let a1 ← Array.index_usize z t
    let i4 ← Array.index_usize a1 0#usize
    let whole ← lift (i3 ||| i4)
    let i5 ←
      if i = 0#usize
      then
        do
        let a2 ← Array.index_usize z t
        let i6 ← Array.index_usize a2 1#usize
        let i7 ← link.HIGH
        let i8 ← lift (core.num.U64.wrapping_mul i6 i7)
        let a3 ← Array.index_usize z t
        let i9 ← Array.index_usize a3 0#usize
        let i10 ← lift (core.num.U64.wrapping_add i8 i9)
        let i11 ← mldsa.ring.reduce i10
        mldsa.ring.sub i11 nu
      else do
           let i6 ← fp.reduce_word whole
           fp.sub i6 nu
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) e
        t
    let e1 := index_mut_back i5
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) e1 t
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← lift (core.num.U64.wrapping_sub whole i7)
    let i9 ← lift (UScalar.cast .U64 nu)
    let low ← lift (core.num.U64.wrapping_sub i8 i9)
    let i10 ← lift (UScalar.cast .U64 i1)
    let i11 ← lift (core.num.U64.wrapping_add low i10)
    let i12 ←
      Array.index_usize (Array.make 2#usize [ link.Q_INVERSE, link.P_INVERSE ])
        i
    let i13 ← lift (core.num.U64.wrapping_mul i11 i12)
    let a2 ← Array.update k1 t i13
    ok (cont (iter1, e1, a2))

/-- [seed_engine::link::{seed_engine::link::State}::sums]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.sums_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (i : Std.Usize) (w : program.Wire) (i1 : Std.U32)
  (z : Array (Array Std.U64 2#usize) 20#usize) (e : alloc.vec.Vec Std.U32)
  (k1 : Array Std.U64 20#usize) :
  Result ((alloc.vec.Vec Std.U32) × (Array Std.U64 20#usize))
  := do
  loop
    (fun (iter1, e1, k2) => link.State.sums_loop0_loop0_loop0.body store1 i w
      i1 z iter1 e1 k2)
    (iter, e, k1)

/-- [seed_engine::link::{seed_engine::link::State}::sums]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.sums_loop0_loop0.body
  (self : link.State) (plan : program.Plan) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec program.Sums)
  (i1 : Std.Usize) (p : program.Place) (w : program.Wire) (w1 : program.Wire)
  (w2 : program.Wire) (w3 : program.Wire)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done store1)
  | some i2 =>
    let sums ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        v1 i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        v1 i2
    let m ← Array.index_usize program.MODULI s.modulus
    let z ←
      link.State.totals self plan
        {
          owner := i,
          numbers := v,
          sums := v1,
          depth := i1,
          list := p,
          left := w,
          right := w1,
          claims := w2,
          last := w3
        } sums.modulus store1
    let e ← alloc.vec.from_elem core.clone.CloneU32 0#u32 m.sums
    let k1 := Array.repeat 20#usize 0#u64
    let (e1, k2) ←
      link.State.sums_loop0_loop0_loop0 { start := 0#usize, «end» := m.sums }
        store1 sums.modulus sums.nu m.value z e k1
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) k2
        { «end» := m.sums }
    let d ← link.lanes s1 m.quotient
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.values sums.quotients
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.handed sums.gaps
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 2#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) z
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) k2
    let v2 := index_mut_back1 (store.Data.Residues e1)
    let v3 := index_mut_back d
    ok (cont (iter1, { store1 with values := v3, handed := v2 }))

/-- [seed_engine::link::{seed_engine::link::State}::sums]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (plan : program.Plan) (store1 : store.Store) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec program.Sums)
  (i1 : Std.Usize) (p : program.Place) (w : program.Wire) (w1 : program.Wire)
  (w2 : program.Wire) (w3 : program.Wire) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2) => link.State.sums_loop0_loop0.body self plan i v v1
      i1 p w w1 w2 w3 iter1 store2)
    (iter, store1)

/-- [seed_engine::link::{seed_engine::link::State}::sums]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.sums_loop0.body
  (self : link.State) (plan : program.Plan) (me : Std.Usize)
  (dealers : alloc.vec.Vec program.Dealer)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done store1)
  | some p =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p
    let i ← if d.owner = me
            then ok (alloc.vec.Vec.len d.sums)
            else ok 0#usize
    let store2 ←
      link.State.sums_loop0_loop0 { start := 0#usize, «end» := i } self plan
        store1 d.owner d.numbers d.sums d.depth d.list d.left d.right 
        d.claims d.last
    ok (cont (iter1, store2))

/-- [seed_engine::link::{seed_engine::link::State}::sums]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.sums_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (plan : program.Plan) (me : Std.Usize) (store1 : store.Store)
  (dealers : alloc.vec.Vec program.Dealer) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2) => link.State.sums_loop0.body self plan me dealers
      iter1 store2)
    (iter, store1)

/-- [seed_engine::link::{seed_engine::link::State}::sums]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.sums
  (self : link.State) (plan : program.Plan) (me : Std.Usize)
  (store1 : store.Store) :
  Result ((core.result.Result Unit Abort) × link.State × store.Store)
  := do
  let b ← link.State.complete self plan
  if b
  then
    let l ← link.link plan
    let i := alloc.vec.Vec.len l.dealers
    let store2 ←
      link.State.sums_loop0 { start := 0#usize, «end» := i } self plan me
        store1 l.dealers
    ok (core.result.Result.Ok (), self, store2)
  else ok (core.result.Result.Err Abort.Order, self, store1)

/-- [seed_engine::link::short_power]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.short_power_loop.body
  (x : k.K) (e : Std.U32) (iter : core.ops.range.Range Std.I32) (out : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ← k.K.square out
    let i1 ← 22#i32 - i
    let i2 ← e >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then let out2 ← k.K.times out1 x
         ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [seed_engine::link::short_power]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.short_power_loop
  (iter : core.ops.range.Range Std.I32) (x : k.K) (e : Std.U32) (out : k.K) :
  Result k.K
  := do
  loop
    (fun (iter1, out1) => link.short_power_loop.body x e iter1 out1)
    (iter, out)

/-- [seed_engine::link::short_power]:
    Source: 'seed-engine/src/link.rs' -/
@[reducible]
def _root_.seed_engine.link.short_power (x : k.K) (e : Std.U32) : Result k.K := do
  link.short_power_loop { start := 0#i32, «end» := 23#i32 } x e k.K.ONE

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.expand_loop0.body
  (iter : core.ops.range.Range Std.Usize) (gamma : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gamma)
  | some i =>
    let i1 ← link.gamma_weight i
    let gamma1 ← alloc.vec.Vec.push gamma i1
    ok (cont (iter1, gamma1))

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.expand_loop0
  (iter : core.ops.range.Range Std.Usize) (gamma : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, gamma1) => link.State.expand_loop0.body iter1 gamma1)
    (iter, gamma)

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop body 3:
    Source: 'seed-engine/src/lib.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.expand_loop1_loop0_loop0.body
  (s : mldsa.keccak.Stream) (chi : Array Std.U64 4#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U64 4#usize))
    (mldsa.keccak.Stream × (Array Std.U64 4#usize)))
  := do
  let a := Array.repeat 4#usize core.num.U64.MAX
  let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 chi a
  if b
  then let (k1, s1) ← k.K.draw s
       ok (cont (s1, k1))
  else ok (done (s, chi))

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop 3:
    Source: 'seed-engine/src/lib.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.expand_loop1_loop0_loop0
  (s : mldsa.keccak.Stream) (chi : Array Std.U64 4#usize) :
  Result (mldsa.keccak.Stream × (Array Std.U64 4#usize))
  := do
  loop
    (fun (s1, chi1) => link.State.expand_loop1_loop0_loop0.body s1 chi1)
    (s, chi)

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.expand_loop1_loop0.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (bases : alloc.vec.Vec k.K)
  («over» : alloc.vec.Vec k.K) (scaled : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K))
    (mldsa.keccak.Stream × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, bases, «over», scaled))
  | some t =>
    let (k1, s1) ← k.K.draw s
    let (s2, chi) ← link.State.expand_loop1_loop0_loop0 s1 k1
    let k2 ← k.K.power k.K.GENERATOR chi
    let bases1 ← alloc.vec.Vec.push bases k2
    let k3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) bases1 t
    let k4 ← k.K.inverse k3
    let over1 ← alloc.vec.Vec.push «over» k4
    let k5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) over1 t
    let m1 ← Array.index_usize program.MODULI m
    let k6 ← link.short_power k5 m1.value
    let scaled1 ← alloc.vec.Vec.push scaled k6
    ok (cont (iter1, s2, bases1, over1, scaled1))

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.expand_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (m : Std.Usize) (bases : alloc.vec.Vec k.K) («over» : alloc.vec.Vec k.K)
  (scaled : alloc.vec.Vec k.K) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec k.K))
  := do
  loop
    (fun (iter1, s1, bases1, over1, scaled1) =>
      link.State.expand_loop1_loop0.body m iter1 s1 bases1 over1 scaled1)
    (iter, s, bases, «over», scaled)

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop body 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.expand_loop1_loop1.body
  (v : alloc.vec.Vec program.Numbers) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some l =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v l
    let i ← lift (UScalar.cast_fromBool .Usize (n.modulus = m))
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v l
    let i1 ← i * n1.count
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.expand_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Numbers)
  (m : Std.Usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => link.State.expand_loop1_loop1.body v m iter1
      count1)
    (iter, count)

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.expand_loop1.body
  (plan : program.Plan) (gamma : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (inverses : alloc.vec.Vec (alloc.vec.Vec k.K))
  (tables : alloc.vec.Vec link.powers.Tables)
  (factors : alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K 64#usize))
  2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec k.K)) × (alloc.vec.Vec link.powers.Tables) ×
    (alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K 64#usize)) 2#usize)))
    (program.Plan × (alloc.vec.Vec (alloc.vec.Vec k.K)) × (alloc.vec.Vec
    link.powers.Tables) × (alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K
    64#usize)) 2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, inverses, tables, factors))
  | some m =>
    let m1 ← Array.index_usize program.MODULI m
    let (s1, bases, «over», scaled) ←
      link.State.expand_loop1_loop0 { start := 0#usize, «end» := m1.sums } s m
        (alloc.vec.Vec.new k.K) (alloc.vec.Vec.new k.K) (alloc.vec.Vec.new k.K)
    let i := alloc.vec.Vec.len plan.numbers
    let count ←
      link.State.expand_loop1_loop1 { start := 0#usize, «end» := i }
        plan.numbers m 0#usize
    let first ←
      if m = 0#usize
      then
        let s2 := alloc.vec.Vec.deref «over»
        let s3 := alloc.vec.Vec.deref gamma
        link.fixed s2 s3
      else
        do
        let s2 := alloc.vec.Vec.deref «over»
        let m2 ← Array.index_usize program.MODULI m
        link.doubled s2 m2.bits
    let s2 := alloc.vec.Vec.deref scaled
    let m2 ← Array.index_usize program.MODULI m
    let v ← link.doubled s2 m2.quotient
    let factors1 ←
      alloc.vec.Vec.push factors (Array.make 2#usize [ first, v ] : Array
        (alloc.vec.Vec (Array k.K 64#usize)) 2#usize)
    let s3 := alloc.vec.Vec.deref bases
    let m3 ← Array.index_usize program.MODULI m
    let t ← link.powers.Tables.new s3 m3.bits count
    let tables1 ← alloc.vec.Vec.push tables t
    let inverses1 ← alloc.vec.Vec.push inverses «over»
    ok (cont (iter1, s1, inverses1, tables1, factors1))

/-- [seed_engine::link::{seed_engine::link::State}::expand]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.expand_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (s : mldsa.keccak.Stream) (gamma : alloc.vec.Vec Std.U32)
  (inverses : alloc.vec.Vec (alloc.vec.Vec k.K))
  (tables : alloc.vec.Vec link.powers.Tables)
  (factors : alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K 64#usize))
  2#usize)) :
  Result (program.Plan × (alloc.vec.Vec (alloc.vec.Vec k.K)) × (alloc.vec.Vec
    link.powers.Tables) × (alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K
    64#usize)) 2#usize)))
  := do
  loop
    (fun (iter1, s1, inverses1, tables1, factors1) =>
      link.State.expand_loop1.body plan gamma iter1 s1 inverses1 tables1
      factors1)
    (iter, s, inverses, tables, factors)

/-- [seed_engine::link::{seed_engine::link::State}::expand]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.expand
  (plan : program.Plan) (rid : Array Std.U8 64#usize)
  (g : Array Std.U8 64#usize) (store1 : store.Store) :
  Result link.Powers
  := do
  let s ← link.coin plan rid store1 2#u8
  let gamma ←
    link.State.expand_loop0 { start := 0#usize, «end» := 23#usize }
      (alloc.vec.Vec.new Std.U32)
  let (b, _) ← program.Plan.linked plan program.Ring.P26
  let i ← lift (UScalar.cast_fromBool .Usize b)
  let i1 ← 1#usize + i
  let (plan1, inverses, tables, factors) ←
    link.State.expand_loop1 { start := 0#usize, «end» := i1 } plan s gamma
      (alloc.vec.Vec.new (alloc.vec.Vec k.K)) (alloc.vec.Vec.new
      link.powers.Tables) (alloc.vec.Vec.new (Array (alloc.vec.Vec (Array k.K
      64#usize)) 2#usize))
  let i2 := alloc.vec.Vec.len plan1.numbers
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec (core.clone.CloneArray
      64#usize k.K.Insts.CoreCloneClone)) (alloc.vec.Vec.new (Array k.K
      64#usize)) i2
  ok { g, inverses, tables, fixed := factors, bases := v, dealer := 0#usize }

/-- [seed_engine::link::{seed_engine::link::State}::coins]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.coins
  (self : link.State) (g : Array Std.U8 64#usize) (owner : Std.Usize) :
  Result link.tree.Coins
  := do
  let i ← rule.TREE_COINS
  let b ← rule.off self.without i
  link.tree.Coins.new g owner (¬ b)

/-- [seed_engine::link::{seed_engine::link::State}::prove]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.prove_loop0_loop0_loop0.body
  (self : link.State) (powers : link.Powers) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (f : program.Factors)
  (i2 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    k.K 64#usize))) (link.Powers × (alloc.vec.Vec (Array k.K 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (powers, rows))
  | some run1 =>
    let i3 := alloc.vec.Vec.len rows
    let i4 ← run1 + 1#usize
    let i5 ← link.RUN * i4
    let «end» ←
      if i3 < i5
      then ok (alloc.vec.Vec.len rows)
      else do
           let i6 ← run1 + 1#usize
           link.RUN * i6
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        link.powers.Tables) powers.tables i2
    let i6 ← link.RUN * run1
    let i7 ← link.RUN * run1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array k.K 64#usize)) rows { start := i7, «end» }
    let s1 ←
      link.State.bases self
        { owner := i, count := i1, bits := v, factors := f, modulus := i2 } t
        i6 s
    let rows1 := index_mut_back s1
    ok (cont (iter1, rows1))

/-- [seed_engine::link::{seed_engine::link::State}::prove]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.prove_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (powers : link.Powers) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (f : program.Factors)
  (i2 : Std.Usize) (rows : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (link.Powers × (alloc.vec.Vec (Array k.K 64#usize)))
  := do
  loop
    (fun (iter1, rows1) => link.State.prove_loop0_loop0_loop0.body self powers
      i i1 v f i2 iter1 rows1)
    (iter, rows)

/-- [seed_engine::link::{seed_engine::link::State}::prove]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.prove_loop0_loop0.body
  (self : link.State) (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (powers : link.Powers) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.Powers)
    (program.Plan × link.Powers))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, powers))
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) plan.numbers i
    let a := Array.repeat 64#usize k.K.ZERO
    let i1 ← core.num.Usize.div_ceil n.count link.powers.LANES
    let rows ←
      alloc.vec.from_elem (core.clone.CloneArray 64#usize
        k.K.Insts.CoreCloneClone) a i1
    let i2 := alloc.vec.Vec.len rows
    let i3 ← core.num.Usize.div_ceil i2 link.RUN
    let (powers1, rows1) ←
      link.State.prove_loop0_loop0_loop0 { start := 0#usize, «end» := i3 } self
        powers n.owner n.count n.bits n.factors n.modulus rows
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Array k.K 64#usize))) powers1.bases i4
    let v1 := index_mut_back rows1
    ok (cont (iter1, { powers1 with bases := v1 }))

/-- [seed_engine::link::{seed_engine::link::State}::prove]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.prove_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (plan : program.Plan) (powers : link.Powers) (v : alloc.vec.Vec Std.Usize) :
  Result (program.Plan × link.Powers)
  := do
  loop
    (fun (iter1, powers1) => link.State.prove_loop0_loop0.body self plan v
      iter1 powers1)
    (iter, powers)

/-- [seed_engine::link::{seed_engine::link::State}::prove]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.prove_loop0.body
  (self : link.State) (me : Std.Usize) (g : Array Std.U8 64#usize)
  (dealers : alloc.vec.Vec program.Dealer)
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (powers : link.Powers) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Plan ×
    store.Store × link.Powers) (store.Store × link.Powers))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, powers))
  | some p =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p
    if d.owner = me
    then
      let i := alloc.vec.Vec.len d.numbers
      let (plan1, powers1) ←
        link.State.prove_loop0_loop0 { start := 0#usize, «end» := i } self plan
          powers d.numbers
      let p1 ← link.wires plan1 d.list
      let coins ← link.State.coins self g me
      let (mask, out) := p1
      let d1 ← store.Store.value store1 mask
      let s ← store.Data.k d1
      let (list, _) ←
        link.tree.prove link.Powers.Insts.Seed_engineLinkTreeLeavesPlanStore
          { powers1 with dealer := p } plan1 store1 d.depth s coins
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store1.values out
      let v := index_mut_back (store.Data.K list)
      ok (cont (iter1, plan1, { store1 with values := v },
        { powers1 with dealer := p }))
    else ok (cont (iter1, plan, store1, powers))

/-- [seed_engine::link::{seed_engine::link::State}::prove]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.prove_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (plan : program.Plan) (me : Std.Usize) (g : Array Std.U8 64#usize)
  (store1 : store.Store) (powers : link.Powers)
  (dealers : alloc.vec.Vec program.Dealer) :
  Result (store.Store × link.Powers)
  := do
  loop
    (fun (iter1, plan1, store2, powers1) => link.State.prove_loop0.body self me
      g dealers iter1 plan1 store2 powers1)
    (iter, plan, store1, powers)

/-- [seed_engine::link::{seed_engine::link::State}::prove]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.prove
  (self : link.State) (plan : program.Plan) (me : Std.Usize)
  (rid : Array Std.U8 64#usize) (g : Array Std.U8 64#usize)
  (store1 : store.Store) :
  Result (link.State × store.Store)
  := do
  let powers ← link.State.expand plan rid g store1
  let l ← link.link plan
  let i := alloc.vec.Vec.len l.dealers
  let (store2, powers1) ←
    link.State.prove_loop0 { start := 0#usize, «end» := i } self plan me g
      store1 powers l.dealers
  ok ({ self with powers := (some powers1) }, store2)

/-- [seed_engine::link::{seed_engine::link::State}::root]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.root_loop0_loop0.body
  (powers : link.Powers) (e : Slice Std.U32) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) (link.Powers ×
    k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (powers, out))
  | some t =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        k.K)) powers.inverses m
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) v t
    let m1 ← Array.index_usize program.MODULI m
    let i ← Slice.index_usize e t
    let i1 ← m1.value - i
    let k2 ← link.short_power k1 i1
    let out1 ← k.K.times out k2
    ok (cont (iter1, out1))

/-- [seed_engine::link::{seed_engine::link::State}::root]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.root_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (powers : link.Powers) (out : k.K)
  (e : Slice Std.U32) (m : Std.Usize) :
  Result (link.Powers × k.K)
  := do
  loop
    (fun (iter1, out1) => link.State.root_loop0_loop0.body powers e m iter1
      out1)
    (iter, out)

/-- [seed_engine::link::{seed_engine::link::State}::root]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.root_loop0.body
  (plan : program.Plan) (v : alloc.vec.Vec program.Sums) (store1 : store.Store)
  (iter : core.ops.range.Range Std.Usize) (powers : link.Powers) (out : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.Powers × k.K)
    k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        v k1
    let d ← link.reply plan store1 s.gaps
    let e ← store.Data.residues d
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        v k1
    let i := Slice.len e
    let (powers1, out1) ←
      link.State.root_loop0_loop0 { start := 0#usize, «end» := i } powers out e
        s1.modulus
    ok (cont (iter1, powers1, out1))

/-- [seed_engine::link::{seed_engine::link::State}::root]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.root_loop0
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec program.Sums) (powers : link.Powers)
  (store1 : store.Store) (out : k.K) :
  Result k.K
  := do
  loop
    (fun (iter1, powers1, out1) => link.State.root_loop0.body plan v store1
      iter1 powers1 out1)
    (iter, powers, out)

/-- [seed_engine::link::{seed_engine::link::State}::root]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.root
  (plan : program.Plan) (d : program.Dealer) (powers : link.Powers)
  (store1 : store.Store) :
  Result k.K
  := do
  let i := alloc.vec.Vec.len d.sums
  link.State.root_loop0 { start := 0#usize, «end» := i } plan d.sums powers
    store1 k.K.ONE

/-- [seed_engine::link::most]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.most_loop.body
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) plan.numbers i
    let o1 ← link.plain n
    match o1 with
    | none => ok (cont (iter1, out))
    | some k1 =>
      if k1 > out
      then ok (cont (iter1, k1))
      else ok (cont (iter1, out))

/-- [seed_engine::link::most]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.most_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => link.most_loop.body plan v iter1 out1)
    (iter, out)

/-- [seed_engine::link::most]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.most
  (plan : program.Plan) (d : program.Dealer) : Result Std.Usize := do
  let i ←
    if d.depth >= link.DEEP
    then ok (alloc.vec.Vec.len d.numbers)
    else ok 0#usize
  link.most_loop { start := 0#usize, «end» := i } plan d.numbers 0#usize

/-- [seed_engine::link::alike]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.alike (a : program.Numbers) (b : program.Numbers) : Result Bool := do
  let b1 ← program.Factors.Insts.CoreCmpPartialEqFactors.eq a.factors b.factors
  if b1
  then
    let v ← link.weights_of a
    let v1 ← link.weights_of b
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 v v1
  else ok false

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.add_shared_loop0_loop0.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (powers : link.Powers) (points : Slice (alloc.vec.Vec k.K))
  (dealers : alloc.vec.Vec program.Dealer) (n : program.Numbers)
  (e : small.Small) (p1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec link.Last)) (done1 : Slice Bool)
  (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (kept : Std.Usize) (rooted : Bool) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    link.Last)) × (Slice Bool) × (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Std.Usize)) × Std.Usize × Bool × Std.Usize) (keys.Terms × link.Powers ×
    (Slice (alloc.vec.Vec link.Last)) × (Slice Bool) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize)) × Std.Usize × Bool))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (t, powers, sums, done1, users, kept, rooted))
  | some l =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p1
    let number ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        d.numbers l
    let d1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        d1.numbers l
    let other ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v6 i3
    let b2 ← link.alike n other
    if b2
    then
      let users1 ← alloc.vec.Vec.push users (p1, number, «at»)
      let (_, index_mut_back) ← Slice.index_mut_usize done1 number
      let d2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Dealer) dealers p1
      let v11 ← Slice.index_usize sums p1
      let b3 ← alloc.vec.Vec.is_empty Global v11
      if b3
      then
        let v12 ← Slice.index_usize points p1
        let s := alloc.vec.Vec.deref v12
        let d3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Dealer) dealers p1
        let i4 ←
          link.most
            {
              terms := t,
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i,
              own_wires := i1,
              link := o,
              weighed := i2,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            } d3
        let v13 ← link.lasts e t.slots s i4
        let (v14, index_mut_back1) ← Slice.index_mut_usize sums p1
        let sums1 := index_mut_back1 v14
        let s1 ← Slice.update sums1 p1 v13
        let v15 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (Array k.K 64#usize))) powers.bases number
        let b4 ← alloc.vec.Vec.is_empty Global v15
        let kept1 ← if b4
                    then ok kept
                    else ok number
        let i5 ← core.num.Usize.div_ceil other.count link.powers.LANES
        let i6 := alloc.vec.Vec.len other.bits
        let i7 ← i5 * i6
        let at1 ← «at» + i7
        let s2 := index_mut_back true
        ok (cont (iter1, s1, s2, users1, kept1, rooted && (d2.depth >=
          link.DEEP), at1))
      else
        let v12 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (Array k.K 64#usize))) powers.bases number
        let b4 ← alloc.vec.Vec.is_empty Global v12
        let kept1 ← if b4
                    then ok kept
                    else ok number
        let i4 ← core.num.Usize.div_ceil other.count link.powers.LANES
        let i5 := alloc.vec.Vec.len other.bits
        let i6 ← i4 * i5
        let at1 ← «at» + i6
        let s := index_mut_back true
        ok (cont (iter1, sums, s, users1, kept1, rooted && (d2.depth >=
          link.DEEP), at1))
    else
      let i4 ← core.num.Usize.div_ceil other.count link.powers.LANES
      let i5 := alloc.vec.Vec.len other.bits
      let i6 ← i4 * i5
      let at1 ← «at» + i6
      ok (cont (iter1, sums, done1, users, kept, rooted, at1))

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.add_shared_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (powers : link.Powers) (points : Slice (alloc.vec.Vec k.K))
  (sums : Slice (alloc.vec.Vec link.Last)) (done1 : Slice Bool)
  (dealers : alloc.vec.Vec program.Dealer) (n : program.Numbers)
  (e : small.Small) (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (kept : Std.Usize) (rooted : Bool) (p1 : Std.Usize) («at» : Std.Usize) :
  Result (keys.Terms × link.Powers × (Slice (alloc.vec.Vec link.Last)) × (Slice
    Bool) × (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) × Std.Usize ×
    Bool)
  := do
  loop
    (fun (iter1, sums1, done2, users1, kept1, rooted1, at1) =>
      link.State.add_shared_loop0_loop0.body t p v v1 v2 v3 v4 v5 v6 v7 i i1 o
      i2 v8 b v9 b1 v10 o1 o2 powers points dealers n e p1 iter1 sums1 done2
      users1 kept1 rooted1 at1)
    (iter, sums, done1, users, kept, rooted, «at»)

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.add_shared_loop0.body
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (points : Slice (alloc.vec.Vec k.K)) (dealers : alloc.vec.Vec program.Dealer)
  (n : program.Numbers) (e : small.Small)
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (powers : link.Powers) (sums : Slice (alloc.vec.Vec link.Last))
  (done1 : Slice Bool)
  (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (kept : Std.Usize) (rooted : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keys.Terms ×
    link.Powers × (Slice (alloc.vec.Vec link.Last)) × (Slice Bool) ×
    (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) × Std.Usize × Bool)
    (link.Powers × (Slice (alloc.vec.Vec link.Last)) × (Slice Bool) ×
    (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) × Std.Usize × Bool))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (powers, sums, done1, users, kept, rooted))
  | some p1 =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p1
    let i3 := alloc.vec.Vec.len d.numbers
    let (t1, powers1, sums1, done2, users1, kept1, rooted1) ←
      link.State.add_shared_loop0_loop0 { start := 0#usize, «end» := i3 } t p v
        v1 v2 v3 v4 v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 powers points sums
        done1 dealers n e users kept rooted p1 0#usize
    ok (cont (iter1, t1, powers1, sums1, done2, users1, kept1, rooted1))

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.add_shared_loop0
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (powers : link.Powers) (points : Slice (alloc.vec.Vec k.K))
  (sums : Slice (alloc.vec.Vec link.Last)) (done1 : Slice Bool)
  (dealers : alloc.vec.Vec program.Dealer) (n : program.Numbers)
  (e : small.Small) (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (kept : Std.Usize) (rooted : Bool) :
  Result (link.Powers × (Slice (alloc.vec.Vec link.Last)) × (Slice Bool) ×
    (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, t1, powers1, sums1, done2, users1, kept1, rooted1) =>
      link.State.add_shared_loop0.body p v v1 v2 v3 v4 v5 v6 v7 i i1 o i2 v8 b
      v9 b1 v10 o1 o2 points dealers n e iter1 t1 powers1 sums1 done2 users1
      kept1 rooted1)
    (iter, t, powers, sums, done1, users, kept, rooted)

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop body 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.add_shared_loop1_loop0_loop0.body
  (word : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bases : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    k.K 64#usize))) (alloc.vec.Vec (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bases)
  | some a =>
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) bases word
    let k1 ← Array.index_usize a1 a
    let i ← Array.index_usize k1 0#usize
    let i1 ← lift (i ^^^ 1#u64)
    let (k2, index_mut_back1) ← Array.index_mut_usize a1 a
    let a2 ← Array.update k2 0#usize i1
    let a3 := index_mut_back1 a2
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.add_shared_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (bases : alloc.vec.Vec (Array k.K 64#usize)) (word : Std.Usize) :
  Result (alloc.vec.Vec (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, bases1) => link.State.add_shared_loop1_loop0_loop0.body word
      iter1 bases1)
    (iter, bases)

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop body 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.add_shared_loop1_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (bases : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    k.K 64#usize))) (alloc.vec.Vec (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bases)
  | some word =>
    let bases1 ←
      link.State.add_shared_loop1_loop0_loop0
        { start := 0#usize, «end» := link.powers.LANES } bases word
    ok (cont (iter1, bases1))

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.add_shared_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (bases : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (alloc.vec.Vec (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, bases1) => link.State.add_shared_loop1_loop0.body iter1
      bases1)
    (iter, bases)

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop body 6:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.add_shared_loop1_loop1_loop0.body
  (e : small.Small) (words : Std.Usize)
  (bases : alloc.vec.Vec (Array k.K 64#usize)) («from» : Std.Usize)
  («at» : Std.Usize) (i : Std.Usize) (planes : Slice Std.U64)
  (slot : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : link.Last)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.Last)
    (small.Small × link.Last))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, sum))
  | some word =>
    let i1 ← i * words
    let i2 ← «at» + i1
    let i3 ← i2 + «from»
    let i4 ← i3 + word
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) bases word
    let i5 ← «from» + word
    let sum1 ← link.Last.add sum (e.m, slot) i4 a planes i5
    ok (cont (iter1, sum1))

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop 6:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.add_shared_loop1_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (e : small.Small) (words : Std.Usize)
  (bases : alloc.vec.Vec (Array k.K 64#usize)) («from» : Std.Usize)
  («at» : Std.Usize) (i : Std.Usize) (sum : link.Last) (planes : Slice Std.U64)
  (slot : Std.Usize) :
  Result (small.Small × link.Last)
  := do
  loop
    (fun (iter1, sum1) => link.State.add_shared_loop1_loop1_loop0.body e words
      bases «from» «at» i planes slot iter1 sum1)
    (iter, sum)

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop body 5:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.add_shared_loop1_loop1.body
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Numbers)
  (store1 : store.Store) (v2 : alloc.vec.Vec (program.Wire × Std.U32))
  (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (words : Std.Usize) (bases : alloc.vec.Vec (Array k.K 64#usize))
  («from» : Std.Usize) (here : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec link.Last)) (e : small.Small) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    link.Last)) × small.Small) ((Slice (alloc.vec.Vec link.Last)) ×
    small.Small))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, e))
  | some step =>
    let i := alloc.vec.Vec.len v2
    let i1 ← step / i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.Usize)) users i1
    let i2 := alloc.vec.Vec.len v2
    let i3 ← step % i2
    let (p, l, «at») := t
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v1 l
    let (wire1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) n.bits i3
    let (v3, index_mut_back) ← Slice.index_mut_usize sums p
    let (_, i4) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) v2 i3
    let i5 ← core.num.U32.ilog2 i4
    let i6 ← lift (UScalar.cast .Usize i5)
    let (sum, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice link.Last)
        v3 i6
    let d ← store.Store.point store1 wire1
    let planes ← store.Data.words d
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v wire1
    let (e1, sum1) ←
      link.State.add_shared_loop1_loop1_loop0
        { start := 0#usize, «end» := here } e words bases «from» «at» i3 sum
        planes n1.slot
    let v4 := index_mut_back1 sum1
    let s := index_mut_back v4
    ok (cont (iter1, s, e1))

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop 5:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.add_shared_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Numbers) (store1 : store.Store)
  (sums : Slice (alloc.vec.Vec link.Last))
  (v2 : alloc.vec.Vec (program.Wire × Std.U32)) (e : small.Small)
  (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (words : Std.Usize) (bases : alloc.vec.Vec (Array k.K 64#usize))
  («from» : Std.Usize) (here : Std.Usize) :
  Result ((Slice (alloc.vec.Vec link.Last)) × small.Small)
  := do
  loop
    (fun (iter1, sums1, e1) => link.State.add_shared_loop1_loop1.body v v1
      store1 v2 users words bases «from» here iter1 sums1 e1)
    (iter, sums, e)

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop body 8:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.add_shared_loop1_loop2_loop0.body
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Numbers)
  (store1 : store.Store) (v2 : alloc.vec.Vec (program.Wire × Std.U32))
  (e : small.Small) (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (chain : link.powers.Chain) (words : Std.Usize)
  (rows : alloc.vec.Vec (Array k.K 64#usize)) (word : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec link.Last)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    link.Last))) ((Slice (alloc.vec.Vec link.Last)) × small.Small ×
    link.powers.Chain))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, e, chain))
  | some step =>
    let i := alloc.vec.Vec.len v2
    let i1 ← step / i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.Usize)) users i1
    let i2 := alloc.vec.Vec.len v2
    let i3 ← step % i2
    let (p, l, «at») := t
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.Usize)) chain.rows i3
    match o1 with
    | none => ok (cont (iter1, sums))
    | some row =>
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Numbers) v1 l
      let (wire1, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (program.Wire × Std.U32)) n.bits i3
      let d ← store.Store.point store1 wire1
      let planes ← store.Data.words d
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) v wire1
      let (v3, index_mut_back) ← Slice.index_mut_usize sums p
      let (l1, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          link.Last) v3 0#usize
      let i4 ← i3 * words
      let i5 ← «at» + i4
      let i6 ← i5 + word
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array k.K
          64#usize)) rows row
      let l2 ← link.Last.add l1 (e.m, n1.slot) i6 a planes word
      let v4 := index_mut_back1 l2
      let s := index_mut_back v4
      ok (cont (iter1, s))

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop 8:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.add_shared_loop1_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Numbers) (store1 : store.Store)
  (sums : Slice (alloc.vec.Vec link.Last))
  (v2 : alloc.vec.Vec (program.Wire × Std.U32)) (e : small.Small)
  (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (chain : link.powers.Chain) (words : Std.Usize)
  (rows : alloc.vec.Vec (Array k.K 64#usize)) (word : Std.Usize) :
  Result ((Slice (alloc.vec.Vec link.Last)) × small.Small × link.powers.Chain)
  := do
  loop
    (fun (iter1, sums1) => link.State.add_shared_loop1_loop2_loop0.body v v1
      store1 v2 e users chain words rows word iter1 sums1)
    (iter, sums)

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop body 7:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.add_shared_loop1_loop2.body
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Numbers)
  (store1 : store.Store) (v2 : alloc.vec.Vec (program.Wire × Std.U32))
  (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (words : Std.Usize) (bases : alloc.vec.Vec (Array k.K 64#usize))
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec link.Last)) (e : small.Small)
  (chain : link.powers.Chain) (rows : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    link.Last)) × small.Small × link.powers.Chain × (alloc.vec.Vec (Array k.K
    64#usize))) ((Slice (alloc.vec.Vec link.Last)) × small.Small ×
    link.powers.Chain × (alloc.vec.Vec (Array k.K 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, e, chain, rows))
  | some word =>
    let i ← word - «from»
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) bases i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) rows 0#usize
    let rows1 := index_mut_back a
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows1)
    let s1 ← link.powers.Chain.run chain s
    let i1 := alloc.vec.Vec.len users
    let i2 := alloc.vec.Vec.len v2
    let i3 ← i1 * i2
    let rows2 := deref_mut_back s1
    let (sums1, e1, chain1) ←
      link.State.add_shared_loop1_loop2_loop0 { start := 0#usize, «end» := i3 }
        v v1 store1 sums v2 e users chain words rows2 word
    ok (cont (iter1, sums1, e1, chain1, rows2))

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop 7:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.add_shared_loop1_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Numbers) (store1 : store.Store)
  (sums : Slice (alloc.vec.Vec link.Last))
  (v2 : alloc.vec.Vec (program.Wire × Std.U32)) (e : small.Small)
  (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (chain : link.powers.Chain) (words : Std.Usize)
  (rows : alloc.vec.Vec (Array k.K 64#usize))
  (bases : alloc.vec.Vec (Array k.K 64#usize)) («from» : Std.Usize) :
  Result ((Slice (alloc.vec.Vec link.Last)) × small.Small × link.powers.Chain ×
    (alloc.vec.Vec (Array k.K 64#usize)))
  := do
  loop
    (fun (iter1, sums1, e1, chain1, rows1) =>
      link.State.add_shared_loop1_loop2.body v v1 store1 v2 users words bases
      «from» iter1 sums1 e1 chain1 rows1)
    (iter, sums, e, chain, rows)

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.add_shared_loop1.body
  (self : link.State) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Numbers) (powers : link.Powers)
  (store1 : store.Store) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec (program.Wire × Std.U32)) (f : program.Factors)
  (i2 : Std.Usize) (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (kept : Std.Usize) (rooted : Bool) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec link.Last)) (e : small.Small)
  (chain : link.powers.Chain) (rows : alloc.vec.Vec (Array k.K 64#usize))
  (bases : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    link.Last)) × small.Small × link.powers.Chain × (alloc.vec.Vec (Array k.K
    64#usize)) × (alloc.vec.Vec (Array k.K 64#usize))) (Slice (alloc.vec.Vec
    link.Last)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some run1 =>
    let «from» ← link.RUN * run1
    let i3 ← link.RUN * run1
    let i4 ← words - i3
    let here ←
      if i4 < link.RUN
      then do
           let i5 ← link.RUN * run1
           words - i5
      else ok link.RUN
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array k.K 64#usize))) powers.bases kept
    let b ← alloc.vec.Vec.is_empty Global v3
    let bases1 ←
      if b
      then
        do
        let t ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            link.powers.Tables) powers.tables i2
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
            (Array k.K 64#usize)) bases { «end» := here }
        let s1 ←
          link.State.bases self
            { owner := i, count := i1, bits := v2, factors := f, modulus := i2
            } t «from» s
        ok (index_mut_back s1)
      else
        do
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
            (Array k.K 64#usize)) bases { «end» := here }
        let v4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (Array k.K 64#usize))) powers.bases kept
        let i5 ← «from» + here
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            (Array k.K 64#usize)) v4 { start := «from», «end» := i5 }
        let s2 ←
          core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 64#usize
            k.K.Insts.CoreMarkerCopy) s s1
        ok (index_mut_back s2)
    let i5 ← if rooted
             then ok here
             else ok 0#usize
    let bases2 ←
      link.State.add_shared_loop1_loop0 { start := 0#usize, «end» := i5 }
        bases1
    let i6 ←
      if rooted
      then
        let i7 := alloc.vec.Vec.len users
        let i8 := alloc.vec.Vec.len v2
        i7 * i8
      else ok 0#usize
    let (sums1, e1) ←
      link.State.add_shared_loop1_loop1 { start := 0#usize, «end» := i6 } v v1
        store1 sums v2 e users words bases2 «from» here
    let i7 ← if rooted
             then ok «from»
             else «from» + here
    let (sums2, e2, chain1, rows1) ←
      link.State.add_shared_loop1_loop2 { start := «from», «end» := i7 } v v1
        store1 sums1 v2 e1 users chain words rows bases2 «from»
    ok (cont (iter1, sums2, e2, chain1, rows1, bases2))

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.add_shared_loop1
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Numbers)
  (powers : link.Powers) (store1 : store.Store)
  (sums : Slice (alloc.vec.Vec link.Last)) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec (program.Wire × Std.U32)) (f : program.Factors)
  (i2 : Std.Usize) (e : small.Small)
  (users : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (kept : Std.Usize) (rooted : Bool) (chain : link.powers.Chain)
  (words : Std.Usize) (rows : alloc.vec.Vec (Array k.K 64#usize))
  (bases : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (Slice (alloc.vec.Vec link.Last))
  := do
  loop
    (fun (iter1, sums1, e1, chain1, rows1, bases1) =>
      link.State.add_shared_loop1.body self v v1 powers store1 i i1 v2 f i2
      users kept rooted words iter1 sums1 e1 chain1 rows1 bases1)
    (iter, sums, e, chain, rows, bases)

/-- [seed_engine::link::{seed_engine::link::State}::add_shared]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.add_shared
  (self : link.State) (plan : program.Plan) (first : Std.Usize)
  (powers : link.Powers) (store1 : store.Store)
  (points : Slice (alloc.vec.Vec k.K)) (sums : Slice (alloc.vec.Vec link.Last))
  (done1 : Slice Bool) :
  Result ((Slice (alloc.vec.Vec link.Last)) × (Slice Bool))
  := do
  let l ← link.link plan
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Numbers)
      plan.numbers first
  let e ← keys.Terms.small plan.terms
  let o ← link.plain n
  let rooted := core.option.Option.is_some o
  let i := alloc.vec.Vec.len l.dealers
  let (powers1, sums1, done2, users, kept, rooted1) ←
    link.State.add_shared_loop0 { start := 0#usize, «end» := i } plan.terms
      plan.parties plan.nodes plan.steps plan.publics plan.lines plan.regions
      plan.ties plan.numbers plan.factors plan.factors_ready plan.own_wires
      plan.link plan.weighed plan.folds plan.run plan.checks plan.covered
      plan.rounds plan.firm plan.seals powers points sums done1 l.dealers n e
      (alloc.vec.Vec.new (Std.Usize × Std.Usize × Std.Usize)) first rooted
  let v ← link.weights_of n
  let s := alloc.vec.Vec.deref v
  let chain ← link.powers.Chain.new s
  let words ← core.num.Usize.div_ceil n.count link.powers.LANES
  let rows ← link.powers.Chain.room chain
  let a := Array.repeat 64#usize k.K.ZERO
  let words1 ← if words < link.RUN
               then ok words
               else ok link.RUN
  let bases ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize
      k.K.Insts.CoreCloneClone) a words1
  let i1 ← core.num.Usize.div_ceil words link.RUN
  let sums2 ←
    link.State.add_shared_loop1 { start := 0#usize, «end» := i1 } self
      plan.nodes plan.numbers powers1 store1 sums1 n.owner n.count n.bits
      n.factors n.modulus e users kept rooted1 chain words rows bases
  ok (sums2, done2)

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.rows_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (i : Std.U64)
  (o : Option link.Powers) (t : keys.Terms) (p : program.Parties)
  (v2 : alloc.vec.Vec program.Node) (v3 : alloc.vec.Vec program.Step)
  (v4 : alloc.vec.Vec program.Shown) (v5 : alloc.vec.Vec program.Line)
  (v6 : alloc.vec.Vec program.Region)
  (v7 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v8 : alloc.vec.Vec program.Numbers) (v9 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (o1 : Option program.Link) (i3 : Std.Usize)
  (v10 : alloc.vec.Vec program.Folds) (b : Bool)
  (v11 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o2 : Option program.firm.Firm) (o3 : Option program.sealed.Seals)
  (powers : link.Powers) (dealers : alloc.vec.Vec program.Dealer)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (ends : alloc.vec.Vec k.K)
  (points : alloc.vec.Vec (alloc.vec.Vec k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    (alloc.vec.Vec (alloc.vec.Vec link.Last)) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec (alloc.vec.Vec k.K))) (store.Store × link.Powers ×
    (alloc.vec.Vec (alloc.vec.Vec link.Last)) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec (alloc.vec.Vec k.K))))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (store1, powers, sums, ends, points))
  | some p1 =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p1
    let d1 ←
      link.reply
        {
          terms := t,
          parties := p,
          nodes := v2,
          steps := v3,
          publics := v4,
          lines := v5,
          regions := v6,
          ties := v7,
          numbers := v8,
          factors := v9,
          factors_ready := i1,
          own_wires := i2,
          link := o1,
          weighed := i3,
          folds := v10,
          run := b,
          checks := v11,
          covered := b1,
          rounds := v12,
          firm := o2,
          seals := o3
        } store1 d.list
    let listed ← store.Data.k d1
    let (_, w) ←
      link.wires
        {
          terms := t,
          parties := p,
          nodes := v2,
          steps := v3,
          publics := v4,
          lines := v5,
          regions := v6,
          ties := v7,
          numbers := v8,
          factors := v9,
          factors_ready := i1,
          own_wires := i2,
          link := o1,
          weighed := i3,
          folds := v10,
          run := b,
          checks := v11,
          covered := b1,
          rounds := v12,
          firm := o2,
          seals := o3
        } d.list
    let d2 ← store.Store.point store1 w
    let own ← store.Data.k d2
    let root ←
      link.State.root
        {
          terms := t,
          parties := p,
          nodes := v2,
          steps := v3,
          publics := v4,
          lines := v5,
          regions := v6,
          ties := v7,
          numbers := v8,
          factors := v9,
          factors_ready := i1,
          own_wires := i2,
          link := o1,
          weighed := i3,
          folds := v10,
          run := b,
          checks := v11,
          covered := b1,
          rounds := v12,
          firm := o2,
          seals := o3
        } d powers store1
    let c ←
      link.State.coins
        { weights := v, factors := v1, without := i, powers := o } powers.g
        d.owner
    let (claims, _) ← link.tree.follow root d.depth listed own c
    let i4 := d.left
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points i4
    let v13 := index_mut_back (store.Data.K claims.left)
    let i5 := d.right
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) v13 i5
    let v14 := index_mut_back1 (store.Data.K claims.right)
    let i6 := d.claims
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) v14 i6
    let sums1 ← alloc.vec.Vec.push sums (alloc.vec.Vec.new link.Last)
    let ends1 ← alloc.vec.Vec.push ends claims.last
    let points1 ← alloc.vec.Vec.push points claims.u
    let v15 := index_mut_back2 (store.Data.K claims.claims)
    ok (cont (iter1, { store1 with points := v15 }, sums1, ends1, points1))

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.rows_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (i : Std.U64)
  (o : Option link.Powers) (t : keys.Terms) (p : program.Parties)
  (v2 : alloc.vec.Vec program.Node) (v3 : alloc.vec.Vec program.Step)
  (v4 : alloc.vec.Vec program.Shown) (v5 : alloc.vec.Vec program.Line)
  (v6 : alloc.vec.Vec program.Region)
  (v7 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v8 : alloc.vec.Vec program.Numbers) (v9 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (o1 : Option program.Link) (i3 : Std.Usize)
  (v10 : alloc.vec.Vec program.Folds) (b : Bool)
  (v11 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o2 : Option program.firm.Firm) (o3 : Option program.sealed.Seals)
  (store1 : store.Store) (powers : link.Powers)
  (dealers : alloc.vec.Vec program.Dealer)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (ends : alloc.vec.Vec k.K)
  (points : alloc.vec.Vec (alloc.vec.Vec k.K)) :
  Result (store.Store × link.Powers × (alloc.vec.Vec (alloc.vec.Vec link.Last))
    × (alloc.vec.Vec k.K) × (alloc.vec.Vec (alloc.vec.Vec k.K)))
  := do
  loop
    (fun (iter1, store2, sums1, ends1, points1) => link.State.rows_loop0.body v
      v1 i o t p v2 v3 v4 v5 v6 v7 v8 v9 i1 i2 o1 i3 v10 b v11 b1 v12 o2 o3
      powers dealers iter1 store2 sums1 ends1 points1)
    (iter, store1, sums, ends, points)

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.rows_loop1_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (i : Std.U64)
  (o : Option link.Powers) (t : keys.Terms) (p : program.Parties)
  (v2 : alloc.vec.Vec program.Node) (v3 : alloc.vec.Vec program.Step)
  (v4 : alloc.vec.Vec program.Shown) (v5 : alloc.vec.Vec program.Line)
  (v6 : alloc.vec.Vec program.Region)
  (v7 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v8 : alloc.vec.Vec program.Numbers) (v9 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (o1 : Option program.Link) (i3 : Std.Usize)
  (v10 : alloc.vec.Vec program.Folds) (b : Bool)
  (v11 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o2 : Option program.firm.Firm) (o3 : Option program.sealed.Seals)
  (store1 : store.Store) (powers : link.Powers)
  (points : alloc.vec.Vec (alloc.vec.Vec k.K)) (v13 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (done1 : alloc.vec.Vec Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec link.Last)) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec
    (alloc.vec.Vec link.Last)) × (alloc.vec.Vec Bool)))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (sums, done1))
  | some l =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v13
        l
    let b2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) done1 i4
    if b2
    then ok (cont (iter1, sums, done1))
    else
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v13 l
      let s := alloc.vec.Vec.deref points
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut done1)
      let (s3, s4) ←
        link.State.add_shared
          { weights := v, factors := v1, without := i, powers := o }
          {
            terms := t,
            parties := p,
            nodes := v2,
            steps := v3,
            publics := v4,
            lines := v5,
            regions := v6,
            ties := v7,
            numbers := v8,
            factors := v9,
            factors_ready := i1,
            own_wires := i2,
            link := o1,
            weighed := i3,
            folds := v10,
            run := b,
            checks := v11,
            covered := b1,
            rounds := v12,
            firm := o2,
            seals := o3
          } i5 powers store1 s s1 s2
      let done2 := deref_mut_back1 s4
      let sums1 := deref_mut_back s3
      ok (cont (iter1, sums1, done2))

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.rows_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (i : Std.U64)
  (o : Option link.Powers) (t : keys.Terms) (p : program.Parties)
  (v2 : alloc.vec.Vec program.Node) (v3 : alloc.vec.Vec program.Step)
  (v4 : alloc.vec.Vec program.Shown) (v5 : alloc.vec.Vec program.Line)
  (v6 : alloc.vec.Vec program.Region)
  (v7 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v8 : alloc.vec.Vec program.Numbers) (v9 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (o1 : Option program.Link) (i3 : Std.Usize)
  (v10 : alloc.vec.Vec program.Folds) (b : Bool)
  (v11 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o2 : Option program.firm.Firm) (o3 : Option program.sealed.Seals)
  (store1 : store.Store) (powers : link.Powers)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last))
  (points : alloc.vec.Vec (alloc.vec.Vec k.K)) (done1 : alloc.vec.Vec Bool)
  (v13 : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec link.Last)) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, sums1, done2) => link.State.rows_loop1_loop0.body v v1 i o t p
      v2 v3 v4 v5 v6 v7 v8 v9 i1 i2 o1 i3 v10 b v11 b1 v12 o2 o3 store1 powers
      points v13 iter1 sums1 done2)
    (iter, sums, done1)

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop body 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.rows_loop1_loop1_loop0.body
  (i : Std.Usize) (p : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.Usize) (j : Std.Usize) (planes : Slice Std.U64)
  (factors : alloc.vec.Vec (Array k.K 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec link.Last))) (alloc.vec.Vec (alloc.vec.Vec link.Last)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some word =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec link.Last)) sums p
    let (l, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice link.Last)
        v1 0#usize
    let i1 := alloc.vec.Vec.len v
    let i2 ← i1 + j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «at» i2
    let i4 ← i3 + word
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) factors word
    let l1 ← link.Last.add l (i, 0#usize) i4 a planes word
    let v2 := index_mut_back1 l1
    let sums1 := index_mut_back v2
    ok (cont (iter1, sums1))

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.rows_loop1_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (p : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) («at» : alloc.vec.Vec Std.Usize)
  (j : Std.Usize) (planes : Slice Std.U64)
  (factors : alloc.vec.Vec (Array k.K 64#usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec link.Last))
  := do
  loop
    (fun (iter1, sums1) => link.State.rows_loop1_loop1_loop0.body i p v «at» j
      planes factors iter1 sums1)
    (iter, sums)

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop body 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.rows_loop1_loop1.body
  (store1 : store.Store) (powers : link.Powers) (e : small.Small)
  (p : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (more : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  («at» : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec link.Last))) (link.Powers × small.Small × (alloc.vec.Vec
    (alloc.vec.Vec link.Last))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (powers, e, sums))
  | some j =>
    let (w, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let d ← store.Store.point store1 w
    let planes ← store.Data.words d
    let (_, i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec (Array k.K 64#usize)) 2#usize)) powers.fixed i
    let (_, _, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let factors ← Array.index_usize a i1
    let i2 := Slice.len planes
    let i3 ← i2 / e.m
    let sums1 ←
      link.State.rows_loop1_loop1_loop0 { start := 0#usize, «end» := i3 } 
        e.m sums p v «at» j planes factors
    ok (cont (iter1, sums1))

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.rows_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (powers : link.Powers) (e : small.Small)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (p : Std.Usize)
  (v : alloc.vec.Vec Std.Usize)
  (more : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  («at» : alloc.vec.Vec Std.Usize) :
  Result (link.Powers × small.Small × (alloc.vec.Vec (alloc.vec.Vec
    link.Last)))
  := do
  loop
    (fun (iter1, sums1) => link.State.rows_loop1_loop1.body store1 powers e p v
      more «at» iter1 sums1)
    (iter, sums)

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop body 5:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.rows_loop1_loop2.body
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parts : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some s =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        link.Last)) sums p
    let s1 := alloc.vec.Vec.deref v
    let k1 ← link.total s1 s
    let parts1 ← alloc.vec.Vec.push parts k1
    ok (cont (iter1, parts1))

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop 5:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.rows_loop1_loop2
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (p : Std.Usize)
  (parts : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, parts1) => link.State.rows_loop1_loop2.body sums p iter1
      parts1)
    (iter, parts)

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.rows_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (i : Std.U64)
  (o : Option link.Powers) (t : keys.Terms) (p : program.Parties)
  (v2 : alloc.vec.Vec program.Node) (v3 : alloc.vec.Vec program.Step)
  (v4 : alloc.vec.Vec program.Shown) (v5 : alloc.vec.Vec program.Line)
  (v6 : alloc.vec.Vec program.Region)
  (v7 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v8 : alloc.vec.Vec program.Numbers) (v9 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (o1 : Option program.Link) (i3 : Std.Usize)
  (v10 : alloc.vec.Vec program.Folds) (b : Bool)
  (v11 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o2 : Option program.firm.Firm) (o3 : Option program.sealed.Seals)
  (dealers : alloc.vec.Vec program.Dealer) (ends : alloc.vec.Vec k.K)
  (points : alloc.vec.Vec (alloc.vec.Vec k.K))
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (powers : link.Powers) (e : small.Small)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (done1 : alloc.vec.Vec Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    link.Powers × small.Small × (alloc.vec.Vec (alloc.vec.Vec link.Last)) ×
    (alloc.vec.Vec Bool)) store.Store)
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done store1)
  | some p1 =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p1
    let d1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p1
    let more ← link.added d1
    let d2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p1
    let «at» ←
      link.starts
        {
          terms := t,
          parties := p,
          nodes := v2,
          steps := v3,
          publics := v4,
          lines := v5,
          regions := v6,
          ties := v7,
          numbers := v8,
          factors := v9,
          factors_ready := i1,
          own_wires := i2,
          link := o1,
          weighed := i3,
          folds := v10,
          run := b,
          checks := v11,
          covered := b1,
          rounds := v12,
          firm := o2,
          seals := o3
        } d2
    let i4 := alloc.vec.Vec.len d.numbers
    let (sums1, done2) ←
      link.State.rows_loop1_loop0 { start := 0#usize, «end» := i4 } v v1 i o t
        p v2 v3 v4 v5 v6 v7 v8 v9 i1 i2 o1 i3 v10 b v11 b1 v12 o2 o3 store1
        powers sums points done1 d.numbers
    let i5 := alloc.vec.Vec.len more
    let (powers1, e1, sums2) ←
      link.State.rows_loop1_loop1 { start := 0#usize, «end» := i5 } store1
        powers e sums1 p1 d.numbers more «at»
    let parts := alloc.vec.Vec.with_capacity k.K t.slots
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) ends p1
    let k2 ← k.K.plus k1 k.K.ONE
    let v13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        link.Last)) sums2 p1
    let s := alloc.vec.Vec.deref v13
    let k3 ← link.total s 0#usize
    let k4 ← k.K.plus k2 k3
    let parts1 ← alloc.vec.Vec.push parts k4
    let parts2 ←
      link.State.rows_loop1_loop2 { start := 1#usize, «end» := t.slots } sums2
        p1 parts1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points d.last
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec link.Last)) sums2 p1
    let sums3 := index_mut_back1 (alloc.vec.Vec.new link.Last)
    let v14 := index_mut_back (store.Data.K parts2)
    ok (cont (iter1, { store1 with points := v14 }, powers1, e1, sums3, done2))

/-- [seed_engine::link::{seed_engine::link::State}::rows]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.rows_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (i : Std.U64)
  (o : Option link.Powers) (t : keys.Terms) (p : program.Parties)
  (v2 : alloc.vec.Vec program.Node) (v3 : alloc.vec.Vec program.Step)
  (v4 : alloc.vec.Vec program.Shown) (v5 : alloc.vec.Vec program.Line)
  (v6 : alloc.vec.Vec program.Region)
  (v7 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v8 : alloc.vec.Vec program.Numbers) (v9 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (o1 : Option program.Link) (i3 : Std.Usize)
  (v10 : alloc.vec.Vec program.Folds) (b : Bool)
  (v11 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o2 : Option program.firm.Firm) (o3 : Option program.sealed.Seals)
  (store1 : store.Store) (powers : link.Powers)
  (dealers : alloc.vec.Vec program.Dealer) (e : small.Small)
  (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (ends : alloc.vec.Vec k.K)
  (points : alloc.vec.Vec (alloc.vec.Vec k.K)) (done1 : alloc.vec.Vec Bool) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2, powers1, e1, sums1, done2) =>
      link.State.rows_loop1.body v v1 i o t p v2 v3 v4 v5 v6 v7 v8 v9 i1 i2 o1
      i3 v10 b v11 b1 v12 o2 o3 dealers ends points iter1 store2 powers1 e1
      sums1 done2)
    (iter, store1, powers, e, sums, done1)

/-- [seed_engine::link::{seed_engine::link::State}::rows]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.rows
  (self : link.State) (plan : program.Plan) (store1 : store.Store) :
  Result (link.State × store.Store)
  := do
  let (o, o1) := core.option.Option.take self.powers
  match o with
  | none => fail panic
  | some powers =>
    let l ← link.link plan
    let e ← keys.Terms.small plan.terms
    let i := alloc.vec.Vec.len l.dealers
    let ends := alloc.vec.Vec.with_capacity k.K i
    let i1 := alloc.vec.Vec.len l.dealers
    let (store2, powers1, sums, ends1, points) ←
      link.State.rows_loop0 { start := 0#usize, «end» := i1 } self.weights
        self.factors self.without o1 plan.terms plan.parties plan.nodes
        plan.steps plan.publics plan.lines plan.regions plan.ties plan.numbers
        plan.factors plan.factors_ready plan.own_wires plan.link plan.weighed
        plan.folds plan.run plan.checks plan.covered plan.rounds plan.firm
        plan.seals store1 powers l.dealers (alloc.vec.Vec.new (alloc.vec.Vec
        link.Last)) ends (alloc.vec.Vec.new (alloc.vec.Vec k.K))
    let i2 := alloc.vec.Vec.len plan.numbers
    let done1 ← alloc.vec.from_elem core.clone.CloneBool false i2
    let i3 := alloc.vec.Vec.len l.dealers
    let store3 ←
      link.State.rows_loop1 { start := 0#usize, «end» := i3 } self.weights
        self.factors self.without o1 plan.terms plan.parties plan.nodes
        plan.steps plan.publics plan.lines plan.regions plan.ties plan.numbers
        plan.factors plan.factors_ready plan.own_wires plan.link plan.weighed
        plan.folds plan.run plan.checks plan.covered plan.rounds plan.firm
        plan.seals store2 powers1 l.dealers e sums ends1 points done1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        k.K.Insts.ZeroizeDefaultIsZeroes) ends1
    ok ({ self with powers := o1 }, store3)

/-- [seed_engine::link::modulo]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.modulo (m : Std.U32) (x : Std.U64) : Result Std.U32 := do
  if m = mldsa.ring.Q
  then mldsa.ring.reduce x
  else fp.reduce_word x

/-- [seed_engine::link::inner]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.inner_loop0_loop0.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Slice.index_usize b i
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i2 i4)
    let sum1 ← lift (core.num.U64.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [seed_engine::link::inner]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.inner_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => link.inner_loop0_loop0.body a b iter1 sum1)
    (iter, sum)

/-- [seed_engine::link::inner]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.inner_loop0.body
  (m : Std.U32) (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some run1 =>
    let first ← 56#usize * run1
    let sum ← lift (UScalar.cast .U64 out)
    let i := Slice.len a
    let i1 ← i - first
    let «end» ← if i1 < 56#usize
                then ok (Slice.len a)
                else first + 56#usize
    let sum1 ← link.inner_loop0_loop0 { start := first, «end» } a b sum
    let out1 ← link.modulo m sum1
    ok (cont (iter1, out1))

/-- [seed_engine::link::inner]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.inner_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.U32) (a : Slice Std.U32)
  (b : Slice Std.U32) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => link.inner_loop0.body m a b iter1 out1)
    (iter, out)

/-- [seed_engine::link::inner]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.inner
  (m : Std.U32) (a : Slice Std.U32) (b : Slice Std.U32) : Result Std.U32 := do
  let i := Slice.len a
  let i1 ← core.num.Usize.div_ceil i 56#usize
  link.inner_loop0 { start := 0#usize, «end» := i1 } m a b 0#u32

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop body 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.gap_loop0_loop0_loop0.body
  (m : Std.U32) (nu : Slice Std.U32) (e : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 26#usize))) (alloc.vec.Vec (Array Std.U32 26#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        26#usize)) out 0#usize
    let i ← Array.index_usize a t
    let i1 ← Slice.index_usize nu t
    let i2 ← lift (core.num.U32.wrapping_add i i1)
    let i3 ← Slice.index_usize e t
    let i4 ← lift (core.num.U32.wrapping_add i2 i3)
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← link.modulo m i5
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 26#usize)) out 0#usize
    let a2 ← Array.update a1 t i6
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop 2:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.gap_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) (m : Std.U32)
  (nu : Slice Std.U32) (e : Slice Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 26#usize))
  := do
  loop
    (fun (iter1, out1) => link.State.gap_loop0_loop0_loop0.body m nu e iter1
      out1)
    (iter, out)

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop body 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.gap_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (store1 : store.Store) (modulus : Std.Usize)
  (dealers : alloc.vec.Vec program.Dealer) (m : Std.U32) (p1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 26#usize))) (alloc.vec.Vec (Array Std.U32 26#usize)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done out)
  | some k1 =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p1
    let sums ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        d.sums k1
    let d1 ← store.Store.point store1 sums.nu
    let nu ← store.Data.residues d1
    let d2 ←
      link.reply
        {
          terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i3,
          own_wires := i4,
          link := o,
          weighed := i5,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } store1 sums.gaps
    let e ← store.Data.residues d2
    let i6 ← if sums.modulus = modulus
             then ok (Slice.len nu)
             else ok 0#usize
    let out1 ←
      link.State.gap_loop0_loop0_loop0 { start := 0#usize, «end» := i6 } out m
        nu e
    ok (cont (iter1, out1))

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop 1:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.gap_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (store1 : store.Store) (modulus : Std.Usize)
  (dealers : alloc.vec.Vec program.Dealer)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) (m : Std.U32) (p1 : Std.Usize)
  :
  Result (alloc.vec.Vec (Array Std.U32 26#usize))
  := do
  loop
    (fun (iter1, out1) => link.State.gap_loop0_loop0.body i i1 a l i2 p v v1 v2
      v3 v4 v5 v6 v7 i3 i4 o i5 v8 b v9 b1 v10 o1 o2 store1 modulus dealers m
      p1 iter1 out1)
    (iter, out)

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop body 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.gap_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (store1 : store.Store) (modulus : Std.Usize)
  (dealers : alloc.vec.Vec program.Dealer) (m : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 26#usize))) (alloc.vec.Vec (Array Std.U32 26#usize)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done out)
  | some p1 =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p1
    let i6 := alloc.vec.Vec.len d.sums
    let out1 ←
      link.State.gap_loop0_loop0 { start := 0#usize, «end» := i6 } i i1 a l i2
        p v v1 v2 v3 v4 v5 v6 v7 i3 i4 o i5 v8 b v9 b1 v10 o1 o2 store1 modulus
        dealers out m p1
    ok (cont (iter1, out1))

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop 0:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.gap_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (store1 : store.Store) (modulus : Std.Usize)
  (dealers : alloc.vec.Vec program.Dealer)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) (m : Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 26#usize))
  := do
  loop
    (fun (iter1, out1) => link.State.gap_loop0.body i i1 a l i2 p v v1 v2 v3 v4
      v5 v6 v7 i3 i4 o i5 v8 b v9 b1 v10 o1 o2 store1 modulus dealers m iter1
      out1)
    (iter, out)

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop body 5:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.gap_loop1_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (m : Std.U32)
  (i : Std.Usize) («at» : Std.Usize) (side : Slice Std.U32) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 26#usize))) (alloc.vec.Vec (Array Std.U32 26#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U32))) v i
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v1 t
    let i1 := Slice.len side
    let i2 ← «at» + i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v2 { start := «at», «end» := i2 }
    let sum ← link.inner m s side
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        26#usize)) out «to»
    let i3 ← Array.index_usize a t
    let i4 ← lift (core.num.U32.wrapping_add i3 m)
    let i5 ← lift (core.num.U32.wrapping_sub i4 sum)
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← link.modulo m i6
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 26#usize)) out «to»
    let a2 ← Array.update a1 t i7
    let v3 := index_mut_back a2
    ok (cont (iter1, v3))

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop 5:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.gap_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) (m : Std.U32) (i : Std.Usize)
  («at» : Std.Usize) (side : Slice Std.U32) («to» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 26#usize))
  := do
  loop
    (fun (iter1, out1) => link.State.gap_loop1_loop0_loop0.body v m i «at» side
      «to» iter1 out1)
    (iter, out)

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop body 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.gap_loop1_loop0.body
  (self : link.State) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Wire)) (store1 : store.Store)
  (m : Std.U32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 26#usize)) × Std.Usize) (link.State × (alloc.vec.Vec (Array Std.U32
    26#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some k1 =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) v1 i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v2 k1
    let d ← store.Store.point store1 w
    let side ← store.Data.residues d
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) v1 i
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v3 k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v w1
    let i1 ← rule.TIE_SLOTS
    let b ← rule.off self.without i1
    let «to» ← if b
               then ok 0#usize
               else ok n.slot
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U32))) self.weights i
    let i2 := alloc.vec.Vec.len v4
    let out1 ←
      link.State.gap_loop1_loop0_loop0 { start := 0#usize, «end» := i2 }
        self.weights out m i «at» side «to»
    let i3 := Slice.len side
    let at1 ← «at» + i3
    ok (cont (iter1, out1, at1))

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop 4:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.gap_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Wire)) (store1 : store.Store)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) (m : Std.U32) (i : Std.Usize)
  («at» : Std.Usize) :
  Result (link.State × (alloc.vec.Vec (Array Std.U32 26#usize)))
  := do
  loop
    (fun (iter1, out1, at1) => link.State.gap_loop1_loop0.body self v v1 store1
      m i iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop body 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.gap_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (store1 : store.Store) (modulus : Std.Usize) (m : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : link.State)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.State ×
    (alloc.vec.Vec (Array Std.U32 26#usize))) (alloc.vec.Vec (Array Std.U32
    26#usize)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done out)
  | some i6 =>
    let i7 ←
      program.Plan.modulus
        {
          terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i3,
          own_wires := i4,
          link := o,
          weighed := i5,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } i6
    let i8 ←
      if i7 = modulus
      then
        do
        let v11 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec program.Wire)) v5 i6
        ok (alloc.vec.Vec.len v11)
      else ok 0#usize
    let (self1, out1) ←
      link.State.gap_loop1_loop0 { start := 0#usize, «end» := i8 } self v v5
        store1 out m i6 0#usize
    ok (cont (iter1, self1, out1))

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop 3:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.gap_loop1
  (iter : core.ops.range.Range Std.Usize) (self : link.State) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (store1 : store.Store) (modulus : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) (m : Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 26#usize))
  := do
  loop
    (fun (iter1, self1, out1) => link.State.gap_loop1.body i i1 a l i2 p v v1
      v2 v3 v4 v5 v6 v7 i3 i4 o i5 v8 b v9 b1 v10 o1 o2 store1 modulus m iter1
      self1 out1)
    (iter, self, out)

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop body 6:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.State.gap_loop2.body
  (out : alloc.vec.Vec (Array Std.U32 26#usize))
  (iter : core.ops.range.Range Std.Usize) (f : alloc.vec.Vec fq.F)
  (p : alloc.vec.Vec fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F)
    × (alloc.vec.Vec fp.P)) ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fp.P)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, p))
  | some s =>
    let (f1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) f s
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut f1)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        26#usize)) out s
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a
        { «end» := fq.DEGREE }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 s2
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        26#usize)) out s
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.P) p s
    let p1 := index_mut_back1 a1
    let a2 := to_slice_mut_back s3
    let f2 := index_mut_back a2
    ok (cont (iter1, f2, p1))

/-- [seed_engine::link::{seed_engine::link::State}::gap]: loop 6:
    Source: 'seed-engine/src/link.rs' -/
@[rust_loop]
def _root_.seed_engine.link.State.gap_loop2
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 26#usize)) (f : alloc.vec.Vec fq.F)
  (p : alloc.vec.Vec fp.P) :
  Result ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fp.P))
  := do
  loop
    (fun (iter1, f1, p1) => link.State.gap_loop2.body out iter1 f1 p1)
    (iter, f, p)

/-- [seed_engine::link::{seed_engine::link::State}::gap]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.State.gap
  (self : link.State) (plan : program.Plan) (store1 : store.Store)
  (modulus : Std.Usize) (slots : Std.Usize) :
  Result store.Data
  := do
  let l ← link.link plan
  let a := Array.repeat 26#usize 0#u32
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 26#usize core.clone.CloneU32) a
      plan.terms.slots
  let m ← Array.index_usize program.MODULI modulus
  let i := alloc.vec.Vec.len l.dealers
  let out1 ←
    link.State.gap_loop0 { start := 0#usize, «end» := i } plan.terms.n
      plan.terms.f plan.terms.holders plan.terms.long plan.terms.slots
      plan.parties plan.nodes plan.steps plan.publics plan.lines plan.regions
      plan.ties plan.numbers plan.factors plan.factors_ready plan.own_wires
      plan.link plan.weighed plan.folds plan.run plan.checks plan.covered
      plan.rounds plan.firm plan.seals store1 modulus l.dealers out m.value
  let i1 := alloc.vec.Vec.len plan.ties
  let out2 ←
    link.State.gap_loop1 { start := 0#usize, «end» := i1 } self plan.terms.n
      plan.terms.f plan.terms.holders plan.terms.long plan.terms.slots
      plan.parties plan.nodes plan.steps plan.publics plan.lines plan.regions
      plan.ties plan.numbers plan.factors plan.factors_ready plan.own_wires
      plan.link plan.weighed plan.folds plan.run plan.checks plan.covered
      plan.rounds plan.firm plan.seals store1 modulus out1 m.value
  let f ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO slots
  let p ← alloc.vec.from_elem fp.P.Insts.CoreCloneClone fp.P.ZERO slots
  let (f1, p1) ←
    link.State.gap_loop2 { start := 0#usize, «end» := slots } out2 f p
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      26#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) out2
  if modulus = 0#usize
  then ok (store.Data.F f1)
  else ok (store.Data.P p1)

end seed_engine
