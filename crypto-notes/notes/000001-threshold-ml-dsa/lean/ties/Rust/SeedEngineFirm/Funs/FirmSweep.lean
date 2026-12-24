-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
import Rust.SeedEngine.Models
import Rust.SeedEngineFirm.Funs.CoreSrcTuple
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.SortUnstable
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Extra.TripleEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Table}::of]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Table.of
  (self : firm.sweep.Table) (set : Std.U32) :
  Result (Std.Usize × Std.U32 × Std.U32)
  := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let i3 ← lift (i &&& i2)
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
      Std.U32 × Std.U32)) self.low i3
  let i4 ← lift (UScalar.cast .Usize set)
  let i5 ← i4 >>> self.half
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
      Std.U32 × Std.U32)) self.high i5
  let (i6, i7, i8) := a
  let i9 ← lift (UScalar.cast .Usize i6)
  let (i10, i11, i12) := b
  let i13 ← lift (UScalar.cast .Usize i10)
  let i14 ← i9 + i13
  let i15 ← mldsa.ring.mul i7 i11
  let i16 ← fp.mul i8 i12
  ok (i14, i15, i16)

/-- [seed_engine::firm::sweep::products]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.products_loop.body
  (logs : firm.sweep.Logs) (factors : Slice firm.sweep.Units)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.U8 × Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × Std.U32 × Std.U32))) (alloc.vec.Vec (Std.U8 × Std.U32 ×
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← set - 1#usize
    let i1 ← lift (set &&& i)
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        Std.U32 × Std.U32)) out i1
    let i2 ← core.num.Usize.trailing_zeros set
    let i3 ← lift (UScalar.cast .Usize i2)
    let f ← Slice.index_usize factors i3
    let (i4, i5, i6) := rest
    let i7 ← lift (UScalar.cast .Usize i4)
    let (i8, i9, i10, _, _) := f
    let i11 ← lift (UScalar.cast .Usize i8)
    let i12 ← Array.index_usize logs.log i11
    let i13 ← lift (UScalar.cast .Usize i12)
    let i14 ← i7 + i13
    let log ← i14 % logs.order
    let i15 ← lift (UScalar.cast .U8 log)
    let i16 ← mldsa.ring.mul i5 i9
    let i17 ← fp.mul i6 i10
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        Std.U32 × Std.U32)) out set
    let out1 := index_mut_back (i15, i16, i17)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::products]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.products_loop
  (iter : core.ops.range.Range Std.Usize) (logs : firm.sweep.Logs)
  (factors : Slice firm.sweep.Units)
  (out : alloc.vec.Vec (Std.U8 × Std.U32 × Std.U32)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, out1) => firm.sweep.products_loop.body logs factors iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::sweep::products]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.products
  (logs : firm.sweep.Logs) (factors : Slice firm.sweep.Units) :
  Result (alloc.vec.Vec (Std.U8 × Std.U32 × Std.U32))
  := do
  let i := Slice.len factors
  let i1 ← 1#usize <<< i
  let out ←
    alloc.vec.from_elem (BuiltinClone (Std.U8 × Std.U32 × Std.U32)) (0#u8,
      1#u32, 1#u32) i1
  let i2 := alloc.vec.Vec.len out
  firm.sweep.products_loop { start := 1#usize, «end» := i2 } logs factors out

/-- [seed_engine::firm::sweep::{impl core::clone::Clone for seed_engine::firm::sweep::Units}::clone]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Units.Insts.CoreCloneClone.clone
  (self : firm.sweep.Units) : Result firm.sweep.Units := do
  ok self

/-- Trait implementation: [seed_engine::firm::sweep::{impl core::clone::Clone for seed_engine::firm::sweep::Units}]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.Units.Insts.CoreCloneClone : core.clone.Clone firm.sweep.Units
  := {
  clone := firm.sweep.Units.Insts.CoreCloneClone.clone
}

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Table}::new]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Table.new
  (logs : firm.sweep.Logs) (factors : Slice firm.sweep.Units) :
  Result firm.sweep.Table
  := do
  let i := Slice.len factors
  let half ← i / 2#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      firm.sweep.Units) factors { «end» := half }
  let low ← firm.sweep.products logs s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice firm.sweep.Units) factors
      { start := half }
  let high ← firm.sweep.products logs s1
  let v ←
    alloc.slice.Slice.to_vec firm.sweep.Units.Insts.CoreCloneClone factors
  ok { half, low, high, factors := v }

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Units}::minus]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Units.minus
  (self : firm.sweep.Units) (b : firm.sweep.Units) :
  Result firm.sweep.Units
  := do
  let (i, i1, i2, a, i3) := self
  let (i4, i5, i6, a1, i7) := b
  let wide ← gr.sub a a1
  let big ← large.sub i3 i7
  let i8 ← lift (i ^^^ i4)
  let i9 ← mldsa.ring.sub i1 i5
  let i10 ← fp.sub i2 i6
  ok (i8, i9, i10, wide, big)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Units}::slot]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Units.slot
  (keys1 : keys.Keys) (s : Std.Usize) : Result firm.sweep.Units := do
  let x ← keys.Terms.slot keys1.terms s
  let i ← lift (UScalar.cast .U64 s)
  let big ← large.sub 0#u64 i
  let i1 ← lift (UScalar.cast .U32 s)
  let i2 ← mldsa.ring.sub 0#u32 i1
  let i3 ← lift (UScalar.cast .U32 s)
  let i4 ← fp.sub 0#u32 i3
  let a ← gr.lift x
  ok (x, i2, i4, a, big)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Units}::holder]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Units.holder (j : Std.Usize) : Result firm.sweep.Units := do
  let i ← lift (UScalar.cast .U8 j)
  let i1 ← i + 1#u8
  let i2 ← lift (UScalar.cast .U32 j)
  let i3 ← i2 + 1#u32
  let i4 ← lift (UScalar.cast .U32 j)
  let i5 ← i4 + 1#u32
  let i6 ← lift (UScalar.cast .U8 j)
  let i7 ← i6 + 1#u8
  let a ← gr.lift i7
  let i8 ← lift (UScalar.cast .U64 j)
  let i9 ← i8 + 1#u64
  ok (i1, i3, i5, a, i9)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Units}::inverse]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Units.inverse
  (self : firm.sweep.Units) (e : small.Small) : Result firm.sweep.Units := do
  let (i, i1, i2, a, i3) := self
  let wide ← gr.inverse e a
  let big ← large.inverse i3
  let i4 ← small.Small.inverse e i
  let i5 ← fq.inverse i1
  let i6 ← fp.inverse i2
  ok (i4, i5, i6, wide, big)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Units}::times]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Units.times
  (self : firm.sweep.Units) (e : small.Small) (b : firm.sweep.Units) :
  Result firm.sweep.Units
  := do
  let (i, i1, i2, a, i3) := self
  let (i4, i5, i6, a1, i7) := b
  let wide ← gr.mul e a a1
  let big ← large.mul i3 i7
  let i8 ← small.Small.mul e i i4
  let i9 ← mldsa.ring.mul i1 i5
  let i10 ← fp.mul i2 i6
  ok (i8, i9, i10, wide, big)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Table}::phi]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Table.phi_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : keys.Tag) (o : keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge) (slot : Std.Usize)
  (e : small.Small) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec firm.sweep.Units) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Units)) (alloc.vec.Vec firm.sweep.Units))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done factors)
  | some u =>
    let u1 ←
      firm.sweep.Units.slot
        {
          terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
          me := i3,
          «name» := a1,
          pairs := v,
          sets := v1,
          seeds := v2,
          crews := v3,
          covers := v4,
          tag := t,
          origin := o,
          salt := a2,
          «seal» := o1
        } slot
    let u2 ← firm.sweep.Units.holder u
    let u3 ← firm.sweep.Units.minus u1 u2
    let below ← firm.sweep.Units.inverse u3 e
    let u4 ← firm.sweep.Units.holder i3
    let u5 ← firm.sweep.Units.holder u
    let u6 ← firm.sweep.Units.minus u4 u5
    let u7 ← firm.sweep.Units.times u6 e below
    let factors1 ← alloc.vec.Vec.push factors u7
    ok (cont (iter1, factors1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Table}::phi]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Table.phi_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : keys.Tag) (o : keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (slot : Std.Usize) (e : small.Small)
  (factors : alloc.vec.Vec firm.sweep.Units) :
  Result (alloc.vec.Vec firm.sweep.Units)
  := do
  loop
    (fun (iter1, factors1) => firm.sweep.Table.phi_loop.body i i1 a l i2 i3 a1
      v v1 v2 v3 v4 t o a2 o1 slot e iter1 factors1)
    (iter, factors)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Table}::phi]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Table.phi
  (keys1 : keys.Keys) (logs : firm.sweep.Logs) (slot : Std.Usize) :
  Result firm.sweep.Table
  := do
  let e ← keys.Terms.small keys1.terms
  let factors ←
    firm.sweep.Table.phi_loop { start := 0#usize, «end» := keys1.terms.n }
      keys1.terms.n keys1.terms.f keys1.terms.holders keys1.terms.long
      keys1.terms.slots keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds
      keys1.crews keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal
      slot e (alloc.vec.Vec.new firm.sweep.Units)
  let s := alloc.vec.Vec.deref factors
  firm.sweep.Table.new logs s

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Logs}::new]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Logs.new_loop.body
  (i : Std.Usize) (i1 : Std.U8) (g : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 256#usize)
  (a1 : Array Std.U8 256#usize) (x : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize) × (Array Std.U8 256#usize) × Std.U8) ((Array Std.U8 256#usize) ×
    (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1))
  | some i2 =>
    let i3 ← lift (UScalar.cast .U8 i2)
    let a2 ← Array.update a1 i2 x
    let i4 ← lift (UScalar.cast .Usize x)
    let a3 ← Array.update a i4 i3
    let x1 ← small.Small.mul { m := i, low := i1 } x g
    ok (cont (iter1, a3, a2, x1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Logs}::new]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Logs.new_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (a : Array Std.U8 256#usize) (a1 : Array Std.U8 256#usize) (g : Std.U8)
  (x : Std.U8) :
  Result ((Array Std.U8 256#usize) × (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, a2, a3, x1) => firm.sweep.Logs.new_loop.body i i1 g iter1 a2
      a3 x1)
    (iter, a, a1, x)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Logs}::new]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Logs.new (e : small.Small) : Result firm.sweep.Logs := do
  let i ← 1#usize <<< e.m
  let i1 ← i - 1#usize
  let a := Array.repeat 256#usize 0#u8
  let a1 := Array.repeat 256#usize 0#u8
  let g ← if e.m = 8#usize
          then ok 3#u8
          else ok 2#u8
  let (a2, a3) ←
    firm.sweep.Logs.new_loop { start := 0#usize, «end» := i1 } e.m e.low a a1 g
      1#u8
  ok { order := i1, log := a2, exp := a3 }

/-- [seed_engine::firm::sweep::RANGE]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.sweep.RANGE : Result Std.Usize := long.PAGE <<< 34#i32

/-- [seed_engine::firm::sweep::BY_WEIGHT]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.sweep.BY_WEIGHT : Result Std.Usize := 1#usize <<< 15#i32

/-- [seed_engine::firm::sweep::WIDE]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.sweep.WIDE : Result (Array Std.Usize 2#usize) := do
  let i ← 1#usize <<< 17#i32
  ok (Array.make 2#usize [ i, 4000#usize ])

/-- [seed_engine::firm::sweep::SPANS]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.sweep.SPANS : Result (Array Std.Usize 2#usize) := firm.sweep.WIDE

/-- [seed_engine::firm::sweep::_]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.sweep._ : Result Unit := do
  let a ← firm.sweep.WIDE
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← i1 + 1#u128
  let i3 ← i2 <<< 46#i32
  let i4 ← 1#u128 <<< 64#i32
  massert (i3 < i4)
  let a1 ← firm.sweep.WIDE
  let i5 ← Array.index_usize a1 1#usize
  let i6 ← lift (UScalar.cast .U64 i5)
  let i7 ← i6 + 1#u64
  let i8 ← i7 * 1020#u64
  let i9 ← i8 * 1020#u64
  let i10 ← 1#u64 <<< 32#i32
  massert (i9 < i10)

/-- Trait implementation: [seed_engine::firm::sweep::{impl core::marker::Copy for seed_engine::firm::sweep::Units}]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.Units.Insts.CoreMarkerCopy : core.marker.Copy firm.sweep.Units
  := {
  cloneInst := firm.sweep.Units.Insts.CoreCloneClone
}

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Units}::ONE]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.sweep.Units.ONE : firm.sweep.Units :=
  (1#u8, 1#u32, 1#u32, gr.ONE, 1#u64)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Broad}::products]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Broad.products_loop.body
  (e : small.Small) (factors : Slice firm.sweep.Units)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((Array Std.U64 8#usize) × Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((Array Std.U64 8#usize) × Std.U64))) (alloc.vec.Vec ((Array Std.U64
    8#usize) × Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← set - 1#usize
    let i1 ← lift (set &&& i)
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
        Std.U64 8#usize) × Std.U64)) out i1
    let i2 ← core.num.Usize.trailing_zeros set
    let i3 ← lift (UScalar.cast .Usize i2)
    let f ← Slice.index_usize factors i3
    let (a, i4) := rest
    let (_, _, _, a1, i5) := f
    let a2 ← gr.mul e a a1
    let i6 ← large.mul i4 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ((Array
        Std.U64 8#usize) × Std.U64)) out set
    let out1 := index_mut_back (a2, i6)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Broad}::products]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Broad.products_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (factors : Slice firm.sweep.Units)
  (out : alloc.vec.Vec ((Array Std.U64 8#usize) × Std.U64)) :
  Result (alloc.vec.Vec ((Array Std.U64 8#usize) × Std.U64))
  := do
  loop
    (fun (iter1, out1) => firm.sweep.Broad.products_loop.body e factors iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Broad}::products]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Broad.products
  (e : small.Small) (factors : Slice firm.sweep.Units) :
  Result (alloc.vec.Vec ((Array Std.U64 8#usize) × Std.U64))
  := do
  let i := Slice.len factors
  let i1 ← 1#usize <<< i
  let out ←
    alloc.vec.from_elem (BuiltinClone ((Array Std.U64 8#usize) × Std.U64))
      (gr.ONE, 1#u64) i1
  let i2 := alloc.vec.Vec.len out
  firm.sweep.Broad.products_loop { start := 1#usize, «end» := i2 } e factors
    out

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Broad}::new]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Broad.new
  (e : small.Small) (table : firm.sweep.Table) : Result firm.sweep.Broad := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      firm.sweep.Units) table.factors { «end» := table.half }
  let v ← firm.sweep.Broad.products e s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      firm.sweep.Units) table.factors { start := table.half }
  let v1 ← firm.sweep.Broad.products e s1
  ok { half := table.half, low := v, high := v1 }

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Broad}::of]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Broad.of
  (self : firm.sweep.Broad) (e : small.Small) (set : Std.U32) :
  Result ((Array Std.U64 8#usize) × Std.U64)
  := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let i3 ← lift (i &&& i2)
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U64
      8#usize) × Std.U64)) self.low i3
  let i4 ← lift (UScalar.cast .Usize set)
  let i5 ← i4 >>> self.half
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U64
      8#usize) × Std.U64)) self.high i5
  let (a1, i6) := a
  let (a2, i7) := b
  let a3 ← gr.mul e a1 a2
  let i8 ← large.mul i6 i7
  ok (a3, i8)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Job}::units]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Job.units_loop.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v x
    let sum1 ← sum + i
    ok (cont (iter1, sum1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Job}::units]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Job.units_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => firm.sweep.Job.units_loop.body v iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Job}::units]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Job.units
  (self : firm.sweep.Job) (t : Std.Usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.lens
  firm.sweep.Job.units_loop { start := t, «end» := i } self.lens 0#usize

/-- [seed_engine::firm::sweep::EACH]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.sweep.EACH : Array Std.Usize 5#usize :=
  Array.make 5#usize [ 2#usize, 4#usize, 12#usize, 4#usize, 2#usize ]

/-- [seed_engine::firm::sweep::SPAN]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.sweep.SPAN : Result Std.Usize := 1#usize <<< 14#i32

/-- [seed_engine::firm::sweep::_#1]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.sweep.__1 : Result Unit := do
  let i ← firm.sweep.SPAN
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← large.ROOM
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← large.P
  let i5 ← lift (UScalar.cast .U128 i4)
  let i6 ← i3 * i5
  let i7 ← core.num.U128.MAX / i6
  massert (i1 < i7)

/-- [seed_engine::firm::sweep::class]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.class
  (ring : program.Ring) : Result (Std.Usize × Std.Usize) := do
  match ring with
  | program.Ring.Bit => ok (0#usize, 2#usize)
  | program.Ring.Residue => ok (1#usize, 4#usize)
  | program.Ring.K => ok (0#usize, 2#usize)
  | program.Ring.F => ok (1#usize, 4#usize)
  | program.Ring.Z _ => ok (3#usize, 4#usize)
  | program.Ring.L _ => ok (3#usize, 4#usize)
  | program.Ring.P => ok (0#usize, 2#usize)
  | program.Ring.Six => ok (0#usize, 2#usize)
  | program.Ring.Short => ok (2#usize, 12#usize)
  | program.Ring.P26 => ok (2#usize, 12#usize)
  | program.Ring.Large => ok (4#usize, 2#usize)
  | program.Ring.Large6 => ok (4#usize, 2#usize)

/-- [seed_engine::firm::sweep::row]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.row
  (e : small.Small) (ring : program.Ring) (count : Std.Usize) (wide : Bool) :
  Result Std.Usize
  := do
  match ring with
  | program.Ring.Bit =>
    if wide
    then
      let i ← core.num.Usize.div_ceil count 8#usize
      let i1 ← e.m * i
      core.num.Usize.div_ceil i1 8#usize
    else core.num.Usize.div_ceil count 64#usize
  | program.Ring.Residue => ok count
  | program.Ring.K => 4#usize * count
  | program.Ring.F => fq.DEGREE * count
  | program.Ring.Z _ => if wide
                        then e.m * count
                        else ok count
  | program.Ring.L _ => 256#usize * count
  | program.Ring.P => ok count
  | program.Ring.Six => ok count
  | program.Ring.Short =>
    if wide
    then let i ← core.num.Usize.div_ceil count 3#usize
         3#usize * i
    else ok count
  | program.Ring.P26 =>
    if wide
    then
      let i ← fp.DEGREE * count
      let i1 ← core.num.Usize.div_ceil i 3#usize
      3#usize * i1
    else fp.DEGREE * count
  | program.Ring.Large => ok count
  | program.Ring.Large6 => 6#usize * count

/-- [seed_engine::firm::sweep::derive]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.derive_loop0.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (these : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (key : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize)) (lanes.States × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, key))
  | some l =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) key
        { start := 5#usize, «end» := 37#usize }
    let i ← Slice.index_usize these l
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let key1 := index_mut_back s2
    let states1 ← lanes.States.absorb states l key1
    ok (cont (iter1, states1, key1))

/-- [seed_engine::firm::sweep::derive]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.derive_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (these : Slice Std.Usize)
  (states : lanes.States) (key : Array Std.U8 136#usize) :
  Result (lanes.States × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, states1, key1) => firm.sweep.derive_loop0.body v these iter1
      states1 key1)
    (iter, states, key)

/-- [seed_engine::firm::sweep::derive]: loop body 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.derive_loop1.body
  (v : alloc.vec.Vec Std.U32) (these : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (input : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize)) lanes.States)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done states)
  | some l =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) input
        { start := 64#usize, «end» := 68#usize }
    let i ← Slice.index_usize these l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let input1 := index_mut_back s2
    let states1 ← lanes.States.absorb states l input1
    ok (cont (iter1, states1, input1))

/-- [seed_engine::firm::sweep::derive]: loop 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.derive_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (these : Slice Std.Usize) (states : lanes.States)
  (input : Array Std.U8 136#usize) :
  Result lanes.States
  := do
  loop
    (fun (iter1, states1, input1) => firm.sweep.derive_loop1.body v these iter1
      states1 input1)
    (iter, states, input)

/-- [seed_engine::firm::sweep::derive]: loop body 3:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.derive_loop2_loop0.body
  (states : lanes.States) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (Array Std.U8 64#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    64#usize))) (lanes.States × (Slice (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, out))
  | some w =>
    let (a, index_mut_back) ← Slice.index_mut_usize out l
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i, «end» := i2 }
    let a1 ← Array.index_usize states.words w
    let i3 ← Array.index_usize a1 l
    let a2 ← lift (core.num.U64.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a2)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a3 := index_mut_back1 s2
    let s3 := index_mut_back a3
    ok (cont (iter1, s3))

/-- [seed_engine::firm::sweep::derive]: loop 3:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.derive_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (out : Slice (Array Std.U8 64#usize)) (l : Std.Usize) :
  Result (lanes.States × (Slice (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, out1) => firm.sweep.derive_loop2_loop0.body states l iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::sweep::derive]: loop body 2:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.derive_loop2.body
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (out : Slice (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Slice
    (Array Std.U8 64#usize))) (lanes.States × (Slice (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, out))
  | some l =>
    let (states1, out1) ←
      firm.sweep.derive_loop2_loop0 { start := 0#usize, «end» := 8#usize }
        states out l
    ok (cont (iter1, states1, out1))

/-- [seed_engine::firm::sweep::derive]: loop 2:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.derive_loop2
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (out : Slice (Array Std.U8 64#usize)) :
  Result (lanes.States × (Slice (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, states1, out1) => firm.sweep.derive_loop2.body iter1 states1
      out1)
    (iter, states, out)

/-- [seed_engine::firm::sweep::derive]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.derive
  (keys1 : keys.Keys) (start : Array Std.U64 25#usize)
  (name1 : Array Std.U8 64#usize) (these : Slice Std.Usize)
  (states : lanes.States) (out : Slice (Array Std.U8 64#usize)) :
  Result (lanes.States × (Slice (Array Std.U8 64#usize)))
  := do
  let key := Array.repeat 136#usize 0#u8
  let input := Array.repeat 136#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) key
      { «end» := 5#usize }
  let s1 ← lift (Array.to_slice lanes.KEY_HEAD)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) input
      { «end» := 64#usize }
  let s4 ← lift (Array.to_slice keys1.name)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let input1 := index_mut_back1 s5
  let (s6, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) input1
      { start := 68#usize, «end» := 132#usize }
  let s7 ← lift (Array.to_slice name1)
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let input2 := index_mut_back2 s8
  let (s9, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) input2
      { start := 132#usize }
  let s10 ← lift (Array.to_slice lanes.INPUT_TAIL)
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  let states1 ← lanes.States.start states start
  let i := Slice.len these
  let input3 := index_mut_back3 s11
  let key1 := index_mut_back s2
  let (states2, key2) ←
    firm.sweep.derive_loop0 { start := 0#usize, «end» := i } keys1.seeds these
      states1 key1
  let states3 ← lanes.States.permute states2
  let i1 := Slice.len these
  let states4 ←
    firm.sweep.derive_loop1 { start := 0#usize, «end» := i1 } keys1.sets these
      states3 input3
  let states5 ← lanes.States.permute states4
  let i2 := Slice.len these
  let (states6, out1) ←
    firm.sweep.derive_loop2 { start := 0#usize, «end» := i2 } states5 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) key2
  ok (states6, out1)

/-- [seed_engine::firm::sweep::{impl seed_engine::ext::Sink for seed_engine::firm::sweep::Fill}::take]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Fill.Insts.Seed_engineExtSink.take
  (self : firm.sweep.Fill) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result firm.sweep.Fill
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let i ← 16#usize * «at»
  let i1 ← 16#usize * «at»
  let i2 := Slice.len bytes
  let i3 ← i1 + i2
  let (s2, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s1
      { start := i, «end» := i3 }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 bytes
  let s4 := index_mut_back s3
  let s5 := as_flattened_mut_back s4
  let v1 := deref_mut_back1 s5
  let z := deref_mut_back v1
  ok z

/-- Trait implementation: [seed_engine::firm::sweep::{impl seed_engine::ext::Sink for seed_engine::firm::sweep::Fill}]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.Fill.Insts.Seed_engineExtSink : ext.Sink firm.sweep.Fill := {
  take := firm.sweep.Fill.Insts.Seed_engineExtSink.take
}

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Fill}::encrypt]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Fill.encrypt
  (self : firm.sweep.Fill) (once : Bool) (cipher : Option ext.Cipher)
  (numbers : Slice (Array Std.U8 16#usize)) :
  Result firm.sweep.Fill
  := do
  match cipher with
  | none => ok self
  | some c =>
    if once
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          16#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self
      let i := Slice.len numbers
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          (Array Std.U8 16#usize)) v { «end» := i }
      let s1 ← ext.Cipher.encrypt c numbers s
      let v1 := index_mut_back s1
      let z := deref_mut_back v1
      ok z
    else ok self

/-- [seed_engine::firm::sweep::ordered]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.ordered_loop.body
  (jobs : Slice firm.sweep.Job) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (order : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize
    × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some i =>
    let j ← Slice.index_usize jobs i
    let j1 ← Slice.index_usize jobs i
    let each ← Array.index_usize firm.sweep.EACH j1.class
    let j2 ← Slice.index_usize jobs i
    let len ← firm.sweep.Job.units j2 t
    if len > 0#usize
    then
      let i1 ← j.at / each
      let i2 ← j.at + len
      let i3 ← core.num.Usize.div_ceil i2 each
      let order1 ← alloc.vec.Vec.push order (i1, i3, i)
      ok (cont (iter1, order1))
    else ok (cont (iter1, order))

/-- [seed_engine::firm::sweep::ordered]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.ordered_loop
  (iter : core.ops.range.Range Std.Usize) (jobs : Slice firm.sweep.Job)
  (t : Std.Usize) (order : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, order1) => firm.sweep.ordered_loop.body jobs t iter1 order1)
    (iter, order)

/-- [seed_engine::firm::sweep::ordered]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.ordered
  (jobs : Slice firm.sweep.Job) (t : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  let i := Slice.len jobs
  let order ←
    firm.sweep.ordered_loop { start := 0#usize, «end» := i } jobs t
      (alloc.vec.Vec.new (Std.Usize × Std.Usize × Std.Usize))
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut order)
  let s1 ←
    core.slice.Slice.sort_unstable (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdUsize
      core.cmp.OrdUsize core.cmp.OrdUsize) s
  ok (deref_mut_back s1)

/-- [seed_engine::firm::sweep::near]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.near
  (out : Slice firm.sweep.Range) (first : Std.Usize) : Result Bool := do
  let b ← core.slice.Slice.is_empty out
  if b
  then ok false
  else
    let i := Slice.len out
    let i1 ← i - 1#usize
    let last ← Slice.index_usize out i1
    let i2 ← last.first + last.count
    let i3 ← i2 + 4#usize
    ok (first <= i3)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Range}::extend]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Range.extend
  (self : firm.sweep.Range) («end» : Std.Usize) (job : Std.Usize) :
  Result firm.sweep.Range
  := do
  let reach ← «end» - self.first
  let i ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize self.count reach
  let v ← alloc.vec.Vec.push self.jobs job
  ok { self with count := i, jobs := v }

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Range}::skip]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Range.skip
  (self : firm.sweep.Range) (once : Bool) : Result Std.Usize := do
  if once
  then 16#usize * self.before
  else ok 0#usize

/-- [seed_engine::firm::sweep::joined]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.joined_loop.body
  (order : Slice (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.sweep.Range) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Range)) (alloc.vec.Vec firm.sweep.Range))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let (first, «end», i) ← Slice.index_usize order k1
    let s := alloc.vec.Vec.deref out
    let b ← firm.sweep.near s first
    if b
    then
      let i1 := alloc.vec.Vec.len out
      let last ← i1 - 1#usize
      let (r, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          firm.sweep.Range) out last
      let r1 ← firm.sweep.Range.extend r «end» i
      let out1 := index_mut_back r1
      ok (cont (iter1, out1))
    else
      let i1 ← «end» - first
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.Usize
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let out1 ←
        alloc.vec.Vec.push out
          ({ first, count := i1, jobs := ret, before := 0#usize } :
          firm.sweep.Range)
      ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::joined]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (order : Slice (Std.Usize × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec firm.sweep.Range) :
  Result (alloc.vec.Vec firm.sweep.Range)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.joined_loop.body order iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::joined]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.joined
  (order : Slice (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec firm.sweep.Range)
  := do
  let i := Slice.len order
  firm.sweep.joined_loop { start := 0#usize, «end» := i } order
    (alloc.vec.Vec.new firm.sweep.Range)

/-- [seed_engine::firm::sweep::ranges]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.ranges_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.sweep.Range) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Range)) (alloc.vec.Vec firm.sweep.Range))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ← k1 - 1#usize
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        firm.sweep.Range) out i
    let i1 ← k1 - 1#usize
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        firm.sweep.Range) out i1
    let before ← r.before + r1.count
    let (r2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        firm.sweep.Range) out k1
    let out1 := index_mut_back { r2 with before }
    ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::ranges]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.ranges_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.sweep.Range) :
  Result (alloc.vec.Vec firm.sweep.Range)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.ranges_loop.body iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::ranges]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.ranges
  (jobs : Slice firm.sweep.Job) (t : Std.Usize) :
  Result (alloc.vec.Vec firm.sweep.Range)
  := do
  let v ← firm.sweep.ordered jobs t
  let s := alloc.vec.Vec.deref v
  let out ← firm.sweep.joined s
  let i := alloc.vec.Vec.len out
  firm.sweep.ranges_loop { start := 1#usize, «end» := i } out

/-- [seed_engine::firm::sweep::load]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.load_loop.body
  (words : Slice (Array Std.U8 4#usize))
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let a ← Slice.index_usize words i
    let i1 ← lift (core.num.U32.from_le_bytes a)
    let s ← Slice.update x i i1
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::load]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.load_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (words : Slice (Array Std.U8 4#usize)) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => firm.sweep.load_loop.body words iter1 x1)
    (iter, x)

/-- [seed_engine::firm::sweep::load]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.load
  (x : Slice Std.U32) (words : Slice (Array Std.U8 4#usize)) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len x
  firm.sweep.load_loop { start := 0#usize, «end» := i } x words

/-- [seed_engine::firm::sweep::add_times]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_times_loop.body
  (x : Slice Std.U32) (w : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize into i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U32.wrapping_mul i2 w)
    let i4 ← lift (core.num.U32.wrapping_add i1 i3)
    let s ← Slice.update into i i4
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::add_times]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_times_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U32)
  (x : Slice Std.U32) (w : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, into1) => firm.sweep.add_times_loop.body x w iter1 into1)
    (iter, into)

/-- [seed_engine::firm::sweep::add_times]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_times
  (into : Slice Std.U32) (x : Slice Std.U32) (w : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len into
  firm.sweep.add_times_loop { start := 0#usize, «end» := i } into x w

/-- [seed_engine::firm::sweep::add_plain]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_plain_loop.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize into i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_add i1 i3)
    let s ← Slice.update into i i4
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::add_plain]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_plain_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  (x : Slice Std.U32) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => firm.sweep.add_plain_loop.body x iter1 into1)
    (iter, into)

/-- [seed_engine::firm::sweep::add_plain]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.add_plain
  (into : Slice Std.U64) (x : Slice Std.U32) (n : Std.Usize) :
  Result (Slice Std.U64)
  := do
  firm.sweep.add_plain_loop { start := 0#usize, «end» := n } into x

/-- [seed_engine::firm::sweep::add_row]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_row_loop.body
  (x : Slice Std.U32) (weight : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sums : firm.sweep.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Sums)
    firm.sweep.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) sums.short
    let i ← c * sums.len
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i }
    let i1 := Slice.len x
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s
        { «end» := i1 }
    let i2 ← Array.index_usize weight c
    let i3 ← lift (UScalar.cast .U32 i2)
    let s2 ← firm.sweep.add_times s1 x i3
    let s3 := index_mut_back1 s2
    let v1 := index_mut_back s3
    let z := deref_mut_back v1
    ok (cont (iter1, { sums with short := z }))

/-- [seed_engine::firm::sweep::add_row]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (sums : firm.sweep.Sums)
  (x : Slice Std.U32) (weight : Array Std.U64 8#usize) :
  Result firm.sweep.Sums
  := do
  loop
    (fun (iter1, sums1) => firm.sweep.add_row_loop.body x weight iter1 sums1)
    (iter, sums)

/-- [seed_engine::firm::sweep::add_row]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.add_row
  (e : small.Small) (sums : firm.sweep.Sums) (x : Slice Std.U32)
  (weight : Array Std.U64 8#usize) :
  Result firm.sweep.Sums
  := do
  firm.sweep.add_row_loop { start := 0#usize, «end» := e.m } sums x weight

/-- [seed_engine::firm::sweep::add_numbers]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_numbers_loop.body
  (e : small.Small) (v : alloc.vec.Vec Std.Usize) (u : firm.sweep.Units)
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (sums : firm.sweep.Sums) (weight : Array Std.U64 8#usize) (x : Slice Std.U32)
  («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool ×
    firm.sweep.Sums × (Array Std.U64 8#usize) × (Slice Std.U32) × Std.Usize)
    (firm.sweep.Sums × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, x))
  | some d =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v d
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) x { «end» := n }
    let i ← 4#usize * «from»
    let i1 ← «from» + n
    let i2 ← 4#usize * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i, «end» := i2 }
    let (s2, _) ← core.slice.Slice.as_chunks 4#usize s1
    let s3 ← firm.sweep.load s s2
    let x1 := index_mut_back s3
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) x1
        { «end» := n }
    let sums1 ← firm.sweep.add_row e sums s4 weight
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sums1.plain
    let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    if b
    then
      let s6 ← firm.sweep.add_plain s5 x1 n
      let from1 ← «from» + n
      let i3 ← d + 1#usize
      let i4 := alloc.vec.Vec.len v
      if i3 < i4
      then
        let (_, _, _, a, _) := u
        let weight1 ← gr.mul e weight a
        let v2 := deref_mut_back1 s6
        let z := deref_mut_back v2
        ok (cont (iter1, true, { sums1 with plain := z }, weight1, x1, from1))
      else
        let v2 := deref_mut_back1 s6
        let z := deref_mut_back v2
        ok (cont (iter1, true, { sums1 with plain := z }, weight, x1, from1))
    else
      let s6 ← firm.sweep.add_plain s5 x1 0#usize
      let from1 ← «from» + n
      let i3 ← d + 1#usize
      let i4 := alloc.vec.Vec.len v
      if i3 < i4
      then
        let (_, _, _, a, _) := u
        let weight1 ← gr.mul e weight a
        let v2 := deref_mut_back1 s6
        let z := deref_mut_back v2
        ok (cont (iter1, false, { sums1 with plain := z }, weight1, x1, from1))
      else
        let v2 := deref_mut_back1 s6
        let z := deref_mut_back v2
        ok (cont (iter1, false, { sums1 with plain := z }, weight, x1, from1))

/-- [seed_engine::firm::sweep::add_numbers]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_numbers_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (v : alloc.vec.Vec Std.Usize) (u : firm.sweep.Units) (b : Bool)
  (sums : firm.sweep.Sums) (bytes : Slice Std.U8)
  (weight : Array Std.U64 8#usize) (x : Slice Std.U32) («from» : Std.Usize) :
  Result (firm.sweep.Sums × (Slice Std.U32))
  := do
  loop
    (fun (iter1, b1, sums1, weight1, x1, from1) =>
      firm.sweep.add_numbers_loop.body e v u bytes iter1 b1 sums1 weight1 x1
      from1)
    (iter, b, sums, weight, x, «from»)

/-- [seed_engine::firm::sweep::add_numbers]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_numbers
  (e : small.Small) (job : firm.sweep.Job) (sums : firm.sweep.Sums)
  (bytes : Slice Std.U8) (t : Std.Usize) (weight : Array Std.U64 8#usize)
  (x : Slice Std.U32) :
  Result (firm.sweep.Sums × (Slice Std.U32))
  := do
  let i := alloc.vec.Vec.len job.lens
  firm.sweep.add_numbers_loop { start := t, «end» := i } e job.lens job.step
    job.own sums bytes weight x 0#usize

/-- [seed_engine::firm::sweep::string]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.string
  (bytes : Array Std.U8 8#usize) («at» : Std.Usize) (long1 : keys.Long)
  (key : Array Std.U8 64#usize) :
  Result Std.U64
  := do
  let x ← lift (core.num.U64.from_le_bytes bytes)
  let i ← large.ROOM
  let b ← ct.open core.core.marker.CopyBool (x >= i)
  if b
  then
    let i1 ← 2#usize * «at»
    let i2 ← large.ROOM
    long.spare_under long1 key i1 i2
  else ok x

/-- [seed_engine::firm::sweep::add_strings]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_strings_loop.body
  (all : Slice (Array Std.U8 8#usize)) («at» : Std.Usize) (weight : Std.U64)
  (long1 : keys.Long) (key : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let a ← Slice.index_usize all i
    let i1 ← «at» + i
    let x ← firm.sweep.string a i1 long1 key
    let i2 ← Slice.index_usize into i
    let i3 ← lift (UScalar.cast .U128 x)
    let i4 ← lift (UScalar.cast .U128 weight)
    let i5 ← lift (core.num.U128.wrapping_mul i3 i4)
    let i6 ← lift (core.num.U128.wrapping_add i2 i5)
    let s ← Slice.update into i i6
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::add_strings]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_strings_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U128)
  (all : Slice (Array Std.U8 8#usize)) («at» : Std.Usize) (weight : Std.U64)
  (long1 : keys.Long) (key : Array Std.U8 64#usize) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, into1) => firm.sweep.add_strings_loop.body all «at» weight
      long1 key iter1 into1)
    (iter, into)

/-- [seed_engine::firm::sweep::add_strings]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_strings
  (into : Slice Std.U128) (all : Slice (Array Std.U8 8#usize))
  (p : (Std.Usize × Std.Usize)) (weight : Std.U64) (long1 : keys.Long)
  (key : Array Std.U8 64#usize) :
  Result (Slice Std.U128)
  := do
  let («at», len) := p
  firm.sweep.add_strings_loop { start := 0#usize, «end» := len } into all «at»
    weight long1 key

/-- [seed_engine::firm::sweep::add_large]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_large
  (job : firm.sweep.Job) (sums : firm.sweep.Sums) (bytes : Slice Std.U8)
  (weight : Std.U64) (long1 : keys.Long) (key : Array Std.U8 64#usize) :
  Result firm.sweep.Sums
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) sums.big
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let (s1, _) ← core.slice.Slice.as_chunks 8#usize bytes
  let s2 ← firm.sweep.add_strings s s1 (job.at, sums.len) weight long1 key
  let v1 := deref_mut_back1 s2
  let z := deref_mut_back v1
  ok { sums with big := z }

/-- [seed_engine::firm::sweep::RUN]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.sweep.RUN : Std.Usize := 32#usize

/-- [seed_engine::firm::sweep::marks]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.marks_loop.body
  (x : Array Std.U32 32#usize) (iter : core.ops.range.Range Std.Usize)
  (short : Bool) (out : Array Std.U32 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (Array Std.U32
    3#usize)) (Array Std.U32 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if short
    then
      let i1 ← Array.index_usize x i
      let i2 ← lift (i1 &&& 1023#u32)
      let i3 ← lift (core.num.U32.wrapping_add i2 3#u32)
      let i4 ← i3 <<< 21#i32
      let i5 ← i4 >>> 31#i32
      let i6 ← i5 <<< i
      let i7 ← Array.index_usize out 0#usize
      let i8 ← lift (i7 ||| i6)
      let out1 ← Array.update out 0#usize i8
      let i9 ← Array.index_usize x i
      let i10 ← i9 >>> 10#i32
      let i11 ← lift (i10 &&& 1023#u32)
      let i12 ← lift (core.num.U32.wrapping_add i11 3#u32)
      let i13 ← i12 <<< 21#i32
      let i14 ← i13 >>> 31#i32
      let i15 ← i14 <<< i
      let i16 ← Array.index_usize out1 1#usize
      let i17 ← lift (i16 ||| i15)
      let out2 ← Array.update out1 1#usize i17
      let i18 ← Array.index_usize x i
      let i19 ← i18 >>> 20#i32
      let i20 ← lift (i19 &&& 1023#u32)
      let i21 ← lift (core.num.U32.wrapping_add i20 3#u32)
      let i22 ← i21 <<< 21#i32
      let i23 ← i22 >>> 31#i32
      let i24 ← i23 <<< i
      let i25 ← Array.index_usize out2 2#usize
      let i26 ← lift (i25 ||| i24)
      let a ← Array.update out2 2#usize i26
      ok (cont (iter1, true, a))
    else
      let i1 ← Array.index_usize x i
      let i2 ← lift (i1 &&& 8388607#u32)
      let i3 ← lift (core.num.U32.wrapping_add i2 8191#u32)
      let i4 ← i3 >>> 23#i32
      let i5 ← i4 <<< i
      let i6 ← Array.index_usize out 0#usize
      let i7 ← lift (i6 ||| i5)
      let a ← Array.update out 0#usize i7
      ok (cont (iter1, false, a))

/-- [seed_engine::firm::sweep::marks]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.marks_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 32#usize)
  (short : Bool) (out : Array Std.U32 3#usize) :
  Result (Array Std.U32 3#usize)
  := do
  loop
    (fun (iter1, short1, out1) => firm.sweep.marks_loop.body x iter1 short1
      out1)
    (iter, short, out)

/-- [seed_engine::firm::sweep::marks]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.marks
  (x : Array Std.U32 32#usize) (short : Bool) : Result Std.U128 := do
  let out := Array.repeat 3#usize 0#u32
  let out1 ←
    firm.sweep.marks_loop { start := 0#usize, «end» := firm.sweep.RUN } x short
      out
  let i ← Array.index_usize out1 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← Array.index_usize out1 1#usize
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< firm.sweep.RUN
  let i5 ← lift (i1 ||| i4)
  let i6 ← Array.index_usize out1 2#usize
  let i7 ← lift (UScalar.cast .U128 i6)
  let i8 ← 2#usize * firm.sweep.RUN
  let i9 ← i7 <<< i8
  let i10 ← lift (i5 ||| i9)
  ct.open core.marker.CopyU128 i10

/-- [seed_engine::firm::sweep::refusals]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.refusals_loop0.body
  (these : Array Std.U32 32#usize) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← Array.index_usize these i
    let i2 ← lift (i1 &&& 1072694271#u32)
    let both ← lift (core.num.U32.wrapping_add i2 3145731#u32)
    let i3 ← Array.index_usize these i
    let i4 ← i3 >>> 10#i32
    let i5 ← lift (i4 &&& 1023#u32)
    let i6 ← lift (core.num.U32.wrapping_add i5 3#u32)
    let i7 ← lift (both ||| i6)
    let over1 ← lift («over» ||| i7)
    ok (cont (iter1, over1))

/-- [seed_engine::firm::sweep::refusals]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.refusals_loop0
  (iter : core.ops.range.Range Std.Usize) (these : Array Std.U32 32#usize)
  («over» : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, over1) => firm.sweep.refusals_loop0.body these iter1 over1)
    (iter, «over»)

/-- [seed_engine::firm::sweep::refusals]: loop body 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.refusals_loop1.body
  (these : Array Std.U32 32#usize) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← Array.index_usize these i
    let i2 ← lift (i1 &&& 8388607#u32)
    let i3 ← lift (core.num.U32.wrapping_add i2 8191#u32)
    let i4 ← i3 >>> 13#i32
    let over1 ← lift («over» ||| i4)
    ok (cont (iter1, over1))

/-- [seed_engine::firm::sweep::refusals]: loop 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.refusals_loop1
  (iter : core.ops.range.Range Std.Usize) (these : Array Std.U32 32#usize)
  («over» : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, over1) => firm.sweep.refusals_loop1.body these iter1 over1)
    (iter, «over»)

/-- [seed_engine::firm::sweep::refusals]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.refusals
  (these : Array Std.U32 32#usize) (short : Bool) : Result Std.U128 := do
  let i ← if short
          then ok firm.sweep.RUN
          else ok 0#usize
  let «over» ←
    firm.sweep.refusals_loop0 { start := 0#usize, «end» := i } these 0#u32
  let i1 ← if short
           then ok 0#usize
           else ok firm.sweep.RUN
  let over1 ←
    firm.sweep.refusals_loop1 { start := 0#usize, «end» := i1 } these «over»
  let i2 ← lift (over1 &&& 1073742848#u32)
  let b ← ct.open core.core.marker.CopyBool (i2 != 0#u32)
  if b
  then firm.sweep.marks these short
  else ok 0#u128

/-- [seed_engine::firm::sweep::SIDE]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.sweep.SIDE : Std.Usize := 16#usize

/-- [seed_engine::firm::sweep::{impl core::clone::Clone for seed_engine::firm::sweep::Source}::clone]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Source.Insts.CoreCloneClone.clone
  (self : firm.sweep.Source) : Result firm.sweep.Source := do
  ok self

/-- Trait implementation: [seed_engine::firm::sweep::{impl core::clone::Clone for seed_engine::firm::sweep::Source}]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.Source.Insts.CoreCloneClone : core.clone.Clone firm.sweep.Source
  := {
  clone := firm.sweep.Source.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::sweep::{impl core::marker::Copy for seed_engine::firm::sweep::Source}]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.Source.Insts.CoreMarkerCopy : core.marker.Copy firm.sweep.Source
  := {
  cloneInst := firm.sweep.Source.Insts.CoreCloneClone
}

/-- [seed_engine::firm::sweep::numbered]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.numbered_loop.body
  (refused : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) («from» : firm.sweep.Source)
  («at» : Array Std.Usize 16#usize)
  (numbers : Array (Array Std.U8 16#usize) 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Source ×
    (Array Std.Usize 16#usize) × (Array (Array Std.U8 16#usize) 16#usize))
    ((Array Std.Usize 16#usize) × (Array (Array Std.U8 16#usize) 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», numbers))
  | some i =>
    let (word, place) ← Slice.index_usize refused i
    let (b, word1) ←
      if «from».short
      then do
           let i1 ← 3#usize * word
           let word2 ← i1 + place
           ok (true, word2)
      else ok (false, word)
    let here ← «from».first + word1
    let a ← Array.update «at» i here
    let i1 ← lift (UScalar.cast_fromBool .U128 b)
    let i2 ← 8#u128 * i1
    let i3 ← 1#u128 + i2
    let i4 ← i3 <<< 64#i32
    let i5 ← lift (UScalar.cast .U128 here)
    let i6 ← lift (i4 ||| i5)
    let a1 ← lift (core.num.U128.to_le_bytes i6)
    let a2 ← Array.update numbers i a1
    ok (cont (iter1, { «from» with short := b }, a, a2))

/-- [seed_engine::firm::sweep::numbered]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.numbered_loop
  (iter : core.ops.range.Range Std.Usize)
  (refused : Slice (Std.Usize × Std.Usize)) («from» : firm.sweep.Source)
  («at» : Array Std.Usize 16#usize)
  (numbers : Array (Array Std.U8 16#usize) 16#usize) :
  Result ((Array Std.Usize 16#usize) × (Array (Array Std.U8 16#usize)
    16#usize))
  := do
  loop
    (fun (iter1, from1, at1, numbers1) => firm.sweep.numbered_loop.body refused
      iter1 from1 at1 numbers1)
    (iter, «from», «at», numbers)

/-- [seed_engine::firm::sweep::numbered]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.numbered
  (refused : Slice (Std.Usize × Std.Usize)) («from» : firm.sweep.Source)
  («at» : Array Std.Usize 16#usize)
  (numbers : Array (Array Std.U8 16#usize) 16#usize) :
  Result ((Array Std.Usize 16#usize) × (Array (Array Std.U8 16#usize)
    16#usize))
  := do
  let i := Slice.len refused
  firm.sweep.numbered_loop { start := 0#usize, «end» := i } refused «from» «at»
    numbers

/-- [seed_engine::firm::sweep::good]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.good
  (block : Array Std.U8 16#usize) («at» : Std.Usize)
  («from» : firm.sweep.Source) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize) :
  Result Std.U32
  := do
  let s ← lift (Array.to_slice block)
  let o ← long.first_good s «from».short
  match cipher with
  | none => long.spare «from».long key «at» «from».short
  | some _ =>
    match o with
    | none => long.spare «from».long key «at» «from».short
    | some x => ok x

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::spares]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Read.spares_loop.body
  (refused : Slice (Std.Usize × Std.Usize)) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize)
  (blocks : Array (Array Std.U8 16#usize) 16#usize)
  («at» : Array Std.Usize 16#usize) (iter : core.ops.range.Range Std.Usize)
  (self : firm.sweep.Read) («from» : firm.sweep.Source) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Read ×
    firm.sweep.Source) firm.sweep.Read)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let a ← Array.index_usize blocks i
    let i1 ← Array.index_usize «at» i
    let good ← firm.sweep.good a i1 «from» cipher key
    let (word, place) ← Slice.index_usize refused i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.x
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        word
    let shift ← 10#usize * place
    let (b, good1) ←
      if «from».short
      then
        do
        let i2 ← 1023#u32 <<< shift
        let i3 ← lift (~~~ i2)
        let i4 ← lift (x &&& i3)
        let i5 ← good <<< shift
        let good2 ← lift (i4 ||| i5)
        ok (true, good2)
      else ok (false, good)
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 word
    let v2 := index_mut_back good1
    let z := deref_mut_back v2
    ok (cont (iter1, { self with x := z }, { «from» with short := b }))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::spares]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Read.spares_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.sweep.Read)
  (refused : Slice (Std.Usize × Std.Usize)) («from» : firm.sweep.Source)
  (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize)
  (blocks : Array (Array Std.U8 16#usize) 16#usize)
  («at» : Array Std.Usize 16#usize) :
  Result firm.sweep.Read
  := do
  loop
    (fun (iter1, self1, from1) => firm.sweep.Read.spares_loop.body refused
      cipher key blocks «at» iter1 self1 from1)
    (iter, self, «from»)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::spares]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Read.spares
  (self : firm.sweep.Read) (refused : Slice (Std.Usize × Std.Usize))
  («from» : firm.sweep.Source) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize) :
  Result firm.sweep.Read
  := do
  let a := Array.repeat 16#usize 0#u8
  let numbers := Array.repeat 16#usize a
  let a1 := Array.repeat 16#usize 0#u8
  let blocks := Array.repeat 16#usize a1
  let n := Slice.len refused
  let «at» := Array.repeat 16#usize 0#usize
  let (at1, numbers1) ← firm.sweep.numbered refused «from» «at» numbers
  let blocks1 ←
    match cipher with
    | none => ok blocks
    | some cipher1 =>
      do
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8
          16#usize))) numbers1 { «end» := n }
      let (s1, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8
          16#usize))) blocks { «end» := n }
      let s2 ← ext.Cipher.encrypt cipher1 s s1
      ok (index_mut_back s2)
  let self1 ←
    firm.sweep.Read.spares_loop { start := 0#usize, «end» := n } self refused
      «from» cipher key blocks1 at1
  let (s, _) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)))
      blocks1 { «end» := n }
  let (s1, _) ← core.slice.SliceArray.as_flattened_mut s
  let _ ← Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s1
  ok self1

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::note]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Read.note_loop.body
  (r : Std.Usize) («from» : firm.sweep.Source) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize) (self : firm.sweep.Read)
  (waiting : firm.sweep.Waiting) (left : Std.U128) :
  Result (ControlFlow (firm.sweep.Read × firm.sweep.Waiting × Std.U128)
    (firm.sweep.Read × firm.sweep.Waiting))
  := do
  if left != 0#u128
  then
    let i ← core.num.U128.trailing_zeros left
    let «at» ← lift (UScalar.cast .Usize i)
    let i1 ← firm.sweep.RUN * r
    let i2 ← «at» % firm.sweep.RUN
    let i3 ← i1 + i2
    let i4 ← «at» / firm.sweep.RUN
    let (_, index_mut_back) ←
      Array.index_mut_usize waiting.refused waiting.count
    let i5 ← waiting.count + 1#usize
    let (self1, a, i6) ←
      if i5 = firm.sweep.SIDE
      then
        do
        let a1 := index_mut_back (i3, i4)
        let s ← lift (Array.to_slice a1)
        let self2 ← firm.sweep.Read.spares self s «from» cipher key
        ok (self2, a1, 0#usize)
      else let a1 := index_mut_back (i3, i4)
           ok (self, a1, i5)
    let i7 ← left - 1#u128
    let left1 ← lift (left &&& i7)
    ok (cont (self1, { refused := a, count := i6 }, left1))
  else ok (done (self, waiting))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::note]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Read.note_loop
  (self : firm.sweep.Read) (r : Std.Usize) (waiting : firm.sweep.Waiting)
  («from» : firm.sweep.Source) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize) (left : Std.U128) :
  Result (firm.sweep.Read × firm.sweep.Waiting)
  := do
  loop
    (fun (self1, waiting1, left1) => firm.sweep.Read.note_loop.body r «from»
      cipher key self1 waiting1 left1)
    (self, waiting, left)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::note]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Read.note
  (self : firm.sweep.Read) (p : (Std.Usize × Std.U128))
  (waiting : firm.sweep.Waiting) («from» : firm.sweep.Source)
  (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize) :
  Result (firm.sweep.Read × firm.sweep.Waiting)
  := do
  let (r, left) := p
  firm.sweep.Read.note_loop self r waiting «from» cipher key left

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::refusals]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Read.refusals
  (self : firm.sweep.Read) (r : Std.Usize) (short : Bool) :
  Result Std.U128
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.x
  let s := alloc.vec.Vec.deref v
  let (s1, _) ← core.slice.Slice.as_chunks 32#usize s
  let a ← Slice.index_usize s1 r
  firm.sweep.refusals a short

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::mend]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Read.mend_loop.body
  («from» : firm.sweep.Source) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (self : firm.sweep.Read) (waiting : firm.sweep.Waiting) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Read ×
    firm.sweep.Waiting) (firm.sweep.Read × firm.sweep.Waiting))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, waiting))
  | some r =>
    let left ← firm.sweep.Read.refusals self r «from».short
    let (self1, waiting1) ←
      firm.sweep.Read.note self (r, left) waiting «from» cipher key
    ok (cont (iter1, self1, waiting1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::mend]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Read.mend_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.sweep.Read)
  (waiting : firm.sweep.Waiting) («from» : firm.sweep.Source)
  (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize) :
  Result (firm.sweep.Read × firm.sweep.Waiting)
  := do
  loop
    (fun (iter1, self1, waiting1) => firm.sweep.Read.mend_loop.body «from»
      cipher key iter1 self1 waiting1)
    (iter, self, waiting)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::mend]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.Read.mend
  (self : firm.sweep.Read) (runs : Std.Usize) (waiting : firm.sweep.Waiting)
  («from» : firm.sweep.Source) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize) :
  Result (firm.sweep.Read × firm.sweep.Waiting)
  := do
  firm.sweep.Read.mend_loop { start := 0#usize, «end» := runs } self waiting
    «from» cipher key

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Read}::all]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Read.all
  (self : firm.sweep.Read) (bytes : Slice Std.U8) («from» : firm.sweep.Source)
  (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize) :
  Result firm.sweep.Read
  := do
  let a := Array.repeat 16#usize (0#usize, 0#usize)
  let (words, _) ← core.slice.Slice.as_chunks 4#usize bytes
  let len := Slice.len words
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.x
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) v { «end» := len }
  let s1 ← firm.sweep.load s words
  let v1 := index_mut_back s1
  let z := deref_mut_back v1
  let (v2, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let i ← len + firm.sweep.RUN
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) v2 { start := len, «end» := i }
  let s3 ← core.slice.Slice.fill core.clone.CloneU32 s2 0#u32
  let v3 := index_mut_back1 s3
  let z1 := deref_mut_back1 v3
  let i1 ← core.num.Usize.div_ceil len firm.sweep.RUN
  let (self1, waiting) ←
    firm.sweep.Read.mend { x := z1, count := len } i1
      { refused := a, count := 0#usize } «from» cipher key
  if waiting.count > 0#usize
  then
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (Std.Usize × Std.Usize)))
        waiting.refused { «end» := waiting.count }
    firm.sweep.Read.spares self1 s4 «from» cipher key
  else ok self1

/-- [seed_engine::firm::sweep::stretch]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.stretch_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize) (len : Std.Usize)
  (t : Std.Usize) (short : Bool) (first : Std.Usize) (d : Std.Usize)
  (n : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (Std.Usize × Std.Usize))
  := do
  let i1 ← d + t
  let i2 := alloc.vec.Vec.len v
  if i1 < i2
  then
    let i3 ← d * len
    let i4 ← i3 - first
    if n = i4
    then
      let i5 ←
        if short
        then
          do
          let i6 ← i % 3#usize
          let i7 ← d + t
          let i8 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) v i7
          let i9 ← i6 + i8
          core.num.Usize.div_ceil i9 3#usize
        else
          do
          let i6 ← d + t
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v i6
      let n1 ← n + i5
      let d1 ← d + 1#usize
      ok (cont (d1, n1))
    else ok (done (n, d))
  else ok (done (n, d))

/-- [seed_engine::firm::sweep::stretch]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.stretch_loop
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize) (len : Std.Usize)
  (t : Std.Usize) (d : Std.Usize) (short : Bool) (first : Std.Usize)
  (n : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (d1, n1) => firm.sweep.stretch_loop.body i v len t short first d1 n1)
    (d, n)

/-- [seed_engine::firm::sweep::stretch]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.stretch
  (job : firm.sweep.Job) (len : Std.Usize) (t : Std.Usize) (d : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let first ← d * len
  firm.sweep.stretch_loop job.at job.lens len t d (job.class = 2#usize) first
    0#usize

/-- [seed_engine::firm::sweep::add_thirds]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_thirds_loop.body
  (x : Slice Std.U32) (w : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U32) (b : Slice Std.U32) (c : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (Slice Std.U32) × (Slice Std.U32)) ((Slice Std.U32) × (Slice Std.U32) ×
    (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b, c))
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (i2 &&& 1023#u32)
    let i4 ← lift (core.num.U32.wrapping_mul i3 w)
    let i5 ← lift (core.num.U32.wrapping_add i1 i4)
    let s ← Slice.update a i i5
    let i6 ← Slice.index_usize b i
    let i7 ← Slice.index_usize x i
    let i8 ← i7 >>> 10#i32
    let i9 ← lift (i8 &&& 1023#u32)
    let i10 ← lift (core.num.U32.wrapping_mul i9 w)
    let i11 ← lift (core.num.U32.wrapping_add i6 i10)
    let s1 ← Slice.update b i i11
    let i12 ← Slice.index_usize c i
    let i13 ← Slice.index_usize x i
    let i14 ← i13 >>> 20#i32
    let i15 ← lift (i14 &&& 1023#u32)
    let i16 ← lift (core.num.U32.wrapping_mul i15 w)
    let i17 ← lift (core.num.U32.wrapping_add i12 i16)
    let s2 ← Slice.update c i i17
    ok (cont (iter1, s, s1, s2))

/-- [seed_engine::firm::sweep::add_thirds]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_thirds_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (c : Slice Std.U32) (x : Slice Std.U32) (w : Std.U32) :
  Result ((Slice Std.U32) × (Slice Std.U32) × (Slice Std.U32))
  := do
  loop
    (fun (iter1, a1, b1, c1) => firm.sweep.add_thirds_loop.body x w iter1 a1 b1
      c1)
    (iter, a, b, c)

/-- [seed_engine::firm::sweep::add_thirds]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_thirds
  (a : Slice Std.U32) (b : Slice Std.U32) (c : Slice Std.U32)
  (x : Slice Std.U32) (w : Std.U32) :
  Result ((Slice Std.U32) × (Slice Std.U32) × (Slice Std.U32))
  := do
  let i := Slice.len x
  firm.sweep.add_thirds_loop { start := 0#usize, «end» := i } a b c x w

/-- [seed_engine::firm::sweep::add_short]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_short
  (sums : Slice Std.U32) (first : Std.Usize) (x : Slice Std.U32)
  (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len sums
  let third ← i / 3#usize
  let n := Slice.len x
  let ((a, rest), split_at_mut_back) ← core.slice.Slice.split_at_mut sums third
  let ((b, c), split_at_mut_back1) ← core.slice.Slice.split_at_mut rest third
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) a
      { start := first }
  let (s1, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s { «end» := n }
  let (s2, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) b
      { start := first }
  let (s3, index_mut_back3) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s2 { «end» := n }
  let (s4, index_mut_back4) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) c
      { start := first }
  let (s5, index_mut_back5) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s4 { «end» := n }
  let i1 ← lift (weight &&& 1023#u32)
  let (s6, s7, s8) ← firm.sweep.add_thirds s1 s3 s5 x i1
  let s9 := index_mut_back1 s6
  let a1 := index_mut_back s9
  let s10 := index_mut_back3 s7
  let b1 := index_mut_back2 s10
  let s11 := index_mut_back5 s8
  let c1 := index_mut_back4 s11
  let rest1 := split_at_mut_back1 (b1, c1)
  ok (split_at_mut_back (a1, rest1))

/-- [seed_engine::firm::sweep::add_long]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_long_loop.body
  (x : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize into i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (i2 &&& 8388607#u32)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (UScalar.cast .U64 weight)
    let i6 ← lift (core.num.U64.wrapping_mul i4 i5)
    let i7 ← lift (core.num.U64.wrapping_add i1 i6)
    let s ← Slice.update into i i7
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::add_long]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_long_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => firm.sweep.add_long_loop.body x weight iter1 into1)
    (iter, into)

/-- [seed_engine::firm::sweep::add_long]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_long
  (into : Slice Std.U64) (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len x
  firm.sweep.add_long_loop { start := 0#usize, «end» := i } into x weight

/-- [seed_engine::firm::sweep::add_own]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_own_loop.body
  (x : Std.U32) (i : Std.Usize) (short : Bool)
  (iter : core.ops.range.Range Std.Usize) (plain : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plain)
  | some k1 =>
    let («at», bits) ←
      if short
      then do
           let i1 ← 3#usize * i
           let i2 ← i1 + k1
           ok (i2, 1023#u32)
      else ok (i, 8388607#u32)
    let i1 ← Slice.index_usize plain «at»
    let i2 ← 10#usize * k1
    let i3 ← x >>> i2
    let i4 ← lift (i3 &&& bits)
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (core.num.U64.wrapping_add i1 i5)
    let s ← Slice.update plain «at» i6
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::add_own]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_own_loop
  (iter : core.ops.range.Range Std.Usize) (plain : Slice Std.U64) (x : Std.U32)
  (i : Std.Usize) (short : Bool) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, plain1) => firm.sweep.add_own_loop.body x i short iter1
      plain1)
    (iter, plain)

/-- [seed_engine::firm::sweep::add_own]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_own
  (plain : Slice Std.U64) (x : Std.U32) (i : Std.Usize) (short : Bool) :
  Result (Slice Std.U64)
  := do
  let i1 ← if short
           then ok 3#usize
           else ok 1#usize
  firm.sweep.add_own_loop { start := 0#usize, «end» := i1 } plain x i short

/-- [seed_engine::firm::sweep::add_owns]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_owns_loop.body
  (x : Slice Std.U32) (short : Bool) (iter : core.ops.range.Range Std.Usize)
  (plain : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plain)
  | some i =>
    let i1 ← Slice.index_usize x i
    let plain1 ← firm.sweep.add_own plain i1 i short
    ok (cont (iter1, plain1))

/-- [seed_engine::firm::sweep::add_owns]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_owns_loop
  (iter : core.ops.range.Range Std.Usize) (plain : Slice Std.U64)
  (x : Slice Std.U32) (short : Bool) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, plain1) => firm.sweep.add_owns_loop.body x short iter1 plain1)
    (iter, plain)

/-- [seed_engine::firm::sweep::add_owns]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.add_owns
  (plain : Slice Std.U64) (x : Slice Std.U32) (count : Std.Usize)
  (short : Bool) :
  Result (Slice Std.U64)
  := do
  firm.sweep.add_owns_loop { start := 0#usize, «end» := count } plain x short

/-- [seed_engine::firm::sweep::add_rows]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_rows_loop.body
  (job : firm.sweep.Job) (read : Slice Std.U32) (t : Std.Usize)
  (weight : Std.U32) (sums : firm.sweep.Sums) («from» : Std.Usize)
  (d : Std.Usize) :
  Result (ControlFlow (firm.sweep.Sums × Std.Usize × Std.Usize)
    firm.sweep.Sums)
  := do
  let i ← d + t
  let i1 := alloc.vec.Vec.len job.lens
  if i < i1
  then
    let first ← d * sums.len
    let (n, next) ← firm.sweep.stretch job sums.len t d
    let (z, z1) ←
      if job.class = 2#usize
      then
        do
        let (v, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) sums.short
        let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
        let i2 ← «from» + n
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) read
            { start := «from», «end» := i2 }
        let s2 ← firm.sweep.add_short s first s1 weight
        let v1 := deref_mut_back1 s2
        let z2 := deref_mut_back v1
        ok (sums.words, z2)
      else
        do
        let (v, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) sums.words
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) v
            { start := first }
        let (s1, index_mut_back1) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
            { «end» := n }
        let i2 ← «from» + n
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) read
            { start := «from», «end» := i2 }
        let s3 ← firm.sweep.add_long s1 s2 weight
        let s4 := index_mut_back1 s3
        let v1 := index_mut_back s4
        let z2 := deref_mut_back v1
        ok (z2, sums.short)
    let from1 ← «from» + n
    ok (cont ({ sums with words := z, short := z1 }, from1, next))
  else ok (done sums)

/-- [seed_engine::firm::sweep::add_rows]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_rows_loop
  (job : firm.sweep.Job) (sums : firm.sweep.Sums) (read : Slice Std.U32)
  (t : Std.Usize) (weight : Std.U32) («from» : Std.Usize) (d : Std.Usize) :
  Result firm.sweep.Sums
  := do
  loop
    (fun (sums1, from1, d1) => firm.sweep.add_rows_loop.body job read t weight
      sums1 from1 d1)
    (sums, «from», d)

/-- [seed_engine::firm::sweep::add_rows]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.add_rows
  (job : firm.sweep.Job) (sums : firm.sweep.Sums) (read : Slice Std.U32)
  (t : Std.Usize) (weight : Std.U32) :
  Result firm.sweep.Sums
  := do
  firm.sweep.add_rows_loop job sums read t weight 0#usize 0#usize

/-- [seed_engine::firm::sweep::add_residues]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_residues
  (job : firm.sweep.Job) (sums : firm.sweep.Sums) (read : firm.sweep.Read)
  (t : Std.Usize) (weight : Std.U32) :
  Result firm.sweep.Sums
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) read.x
  let s := alloc.vec.Vec.deref v
  let sums1 ← firm.sweep.add_rows job sums s t weight
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) sums1.plain
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) read.x
  let s2 := alloc.vec.Vec.deref v2
  if job.own
  then
    let s3 ← firm.sweep.add_owns s1 s2 read.count (job.class = 2#usize)
    let v3 := deref_mut_back1 s3
    let z := deref_mut_back v3
    ok { sums1 with plain := z }
  else
    let s3 ← firm.sweep.add_owns s1 s2 0#usize (job.class = 2#usize)
    let v3 := deref_mut_back1 s3
    let z := deref_mut_back v3
    ok { sums1 with plain := z }

/-- [seed_engine::firm::sweep::add_bytes]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_bytes_loop.body
  («from» : Slice (Array Std.U8 8#usize))
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some w =>
    let a ← Slice.index_usize «from» w
    let i ← lift (core.num.U64.from_le_bytes a)
    let i1 ← Slice.index_usize into w
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update into w i2
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::add_bytes]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  («from» : Slice (Array Std.U8 8#usize)) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => firm.sweep.add_bytes_loop.body «from» iter1 into1)
    (iter, into)

/-- [seed_engine::firm::sweep::add_bytes]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_bytes
  (into : Slice Std.U64) («from» : Slice (Array Std.U8 8#usize)) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len into
  firm.sweep.add_bytes_loop { start := 0#usize, «end» := i } into «from»

/-- [seed_engine::firm::sweep::add_under]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_under_loop.body
  (i : Std.Usize) («from» : Slice (Array Std.U8 8#usize)) (log : Std.Usize)
  (by_weight : Bool) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (left : Std.U32) :
  Result (ControlFlow ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × Std.U32)
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  if left != 0#u32
  then
    let «at» ←
      if by_weight
      then ok log
      else
        do
        let i1 ← core.num.U32.trailing_zeros left
        ok (UScalar.cast .Usize i1)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← i * «at»
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) v { start := i1 }
    let i2 := Slice.len «from»
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := i2 }
    let s2 ← firm.sweep.add_bytes s1 «from»
    let i3 ← left - 1#u32
    let left1 ← lift (left &&& i3)
    let s3 := index_mut_back1 s2
    let v1 := index_mut_back s3
    let z1 := deref_mut_back v1
    ok (cont (z1, left1))
  else ok (done z)

/-- [seed_engine::firm::sweep::add_under]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_under_loop
  (i : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  («from» : Slice (Array Std.U8 8#usize)) (log : Std.Usize) (by_weight : Bool)
  (left : Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (z1, left1) => firm.sweep.add_under_loop.body i «from» log by_weight
      z1 left1)
    (z, left)

/-- [seed_engine::firm::sweep::add_under]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_under
  (logs : firm.sweep.Logs) (sums : firm.sweep.Sums)
  («from» : Slice (Array Std.U8 8#usize)) (log : Std.Usize) :
  Result firm.sweep.Sums
  := do
  let (by_weight, left) ←
    if sums.by_weight = 1#usize
    then ok (true, 1#u32)
    else
      do
      let i ← Array.index_usize logs.exp log
      let left1 ← lift (UScalar.cast .U32 i)
      ok (false, left1)
  let z ←
    firm.sweep.add_under_loop sums.len sums.words «from» log by_weight left
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) sums.plain
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← firm.sweep.add_bytes s «from»
  let v1 := deref_mut_back1 s1
  let z1 := deref_mut_back v1
  ok { sums with words := z, plain := z1 }

/-- [seed_engine::firm::sweep::add_words]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_words_loop.body
  (i : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.U8 256#usize)
  (v : alloc.vec.Vec Std.Usize) (bytes : Slice Std.U8) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : firm.sweep.Sums)
  (log : Std.Usize) («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Sums ×
    Std.Usize × Std.Usize) firm.sweep.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some d =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v d
    let i1 ← 8#usize * n
    let i2 ← «from» + i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := «from», «end» := i2 }
    let (s1, _) ← core.slice.Slice.as_chunks 8#usize s
    let sums1 ←
      firm.sweep.add_under { order := i, log := a, exp := a1 } sums s1 log
    let i3 ← 8#usize * n
    let from1 ← «from» + i3
    let log1 ← log + step
    if log1 >= i
    then let log2 ← log1 - i
         ok (cont (iter1, sums1, log2, from1))
    else ok (cont (iter1, sums1, log1, from1))

/-- [seed_engine::firm::sweep::add_words]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_words_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.U8 256#usize)
  (v : alloc.vec.Vec Std.Usize) (sums : firm.sweep.Sums) (bytes : Slice Std.U8)
  (step : Std.Usize) (log : Std.Usize) («from» : Std.Usize) :
  Result firm.sweep.Sums
  := do
  loop
    (fun (iter1, sums1, log1, from1) => firm.sweep.add_words_loop.body i a a1 v
      bytes step iter1 sums1 log1 from1)
    (iter, sums, log, «from»)

/-- [seed_engine::firm::sweep::add_words]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.add_words
  (logs : firm.sweep.Logs) (job : firm.sweep.Job) (sums : firm.sweep.Sums)
  (bytes : Slice Std.U8) (t : Std.Usize) (log : Std.Usize) :
  Result firm.sweep.Sums
  := do
  let (i, _, _, _, _) := job.step
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Array.index_usize logs.log i1
  let step ← lift (UScalar.cast .Usize i2)
  let log1 ← log % logs.order
  let i3 := alloc.vec.Vec.len job.lens
  firm.sweep.add_words_loop { start := t, «end» := i3 } logs.order logs.log
    logs.exp job.lens sums bytes step log1 0#usize

/-- [seed_engine::firm::sweep::planes]: loop body 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.planes_loop0_loop0.body
  (words : Slice Std.U64) (each : Std.Usize) (w : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← c * each
    let «at» ← i1 + i
    let i2 ← «at» / 8#usize
    let i3 ← Slice.index_usize words i2
    let i4 ← «at» % 8#usize
    let i5 ← 8#usize * i4
    let i6 ← i3 >>> i5
    let i7 ← lift (i6 &&& 255#u64)
    let i8 ← i % 8#usize
    let i9 ← 8#usize * i8
    let i10 ← i7 <<< i9
    let i11 ← c * w
    let i12 ← i / 8#usize
    let i13 ← i11 + i12
    let i14 ← Slice.index_usize out i13
    let i15 ← lift (i14 ||| i10)
    let s ← Slice.update out i13 i15
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::planes]: loop 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.planes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (out : Slice Std.U64) (each : Std.Usize) (w : Std.Usize) (c : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.planes_loop0_loop0.body words each w c
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::planes]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.planes_loop0.body
  (words : Slice Std.U64) (each : Std.Usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      firm.sweep.planes_loop0_loop0 { start := 0#usize, «end» := each } words
        out each w c
    ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::planes]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.planes_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (out : Slice Std.U64) (each : Std.Usize) (w : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.planes_loop0.body words each w iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::planes]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.planes
  (m : Std.Usize) (count : Std.Usize) (words : Slice Std.U64)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let each ← core.num.Usize.div_ceil count 8#usize
  let w ← core.num.Usize.div_ceil count 64#usize
  let out1 ← core.slice.Slice.fill core.clone.CloneU64 out 0#u64
  firm.sweep.planes_loop0 { start := 0#usize, «end» := m } words out1 each w

/-- [seed_engine::firm::sweep::clear]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.clear_loop.body
  (count : Std.Usize) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some c =>
    let i ← count % 64#usize
    let i1 ← 1#u64 <<< i
    let i2 ← i1 - 1#u64
    let i3 ← c + 1#usize
    let i4 ← i3 * w
    let i5 ← i4 - 1#usize
    let i6 ← Slice.index_usize x i5
    let i7 ← lift (i6 &&& i2)
    let s ← Slice.update x i5 i7
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::clear]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.clear_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (x : Slice Std.U64) (w : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => firm.sweep.clear_loop.body count w iter1 x1)
    (iter, x)

/-- [seed_engine::firm::sweep::clear]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.clear
  (count : Std.Usize) (x : Slice Std.U64) : Result (Slice Std.U64) := do
  let w ← core.num.Usize.div_ceil count 64#usize
  let b ← core.num.Usize.is_multiple_of count 64#usize
  let i ← if b
          then ok 0#usize
          else let i1 := Slice.len x
               i1 / w
  firm.sweep.clear_loop { start := 0#usize, «end» := i } count x w

/-- [seed_engine::firm::sweep::add_plane]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_plane_loop.body
  («at» : Std.Usize) (words : Slice Std.U64) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← «from» + i
    let i2 ← Slice.index_usize words i1
    let i3 ← «at» + i
    let i4 ← Slice.index_usize into i3
    let i5 ← lift (i4 ^^^ i2)
    let s ← Slice.update into i3 i5
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::add_plane]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_plane_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  («at» : Std.Usize) (words : Slice Std.U64) («from» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => firm.sweep.add_plane_loop.body «at» words «from»
      iter1 into1)
    (iter, into)

/-- [seed_engine::firm::sweep::add_plane]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.add_plane
  (into : Slice Std.U64) («at» : Std.Usize) (words : Slice Std.U64)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  firm.sweep.add_plane_loop { start := 0#usize, «end» := len } into «at» words
    «from»

/-- [seed_engine::firm::sweep::add_planes]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.add_planes_loop.body
  (weight : Std.U8) (words : Slice Std.U64) (a : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← c * len
    let i1 ← a * len
    let i2 ← weight >>> c
    let i3 ← lift (i2 &&& 1#u8)
    if i3 = 1#u8
    then
      let planes1 ← firm.sweep.add_plane planes i words i1 len
      ok (cont (iter1, planes1))
    else
      let planes1 ← firm.sweep.add_plane planes i words i1 0#usize
      ok (cont (iter1, planes1))

/-- [seed_engine::firm::sweep::add_planes]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.add_planes_loop
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U8)
  (words : Slice Std.U64) (a : Std.Usize) (len : Std.Usize)
  (planes : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => firm.sweep.add_planes_loop.body weight words a len
      iter1 planes1)
    (iter, planes)

/-- [seed_engine::firm::sweep::add_planes]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.add_planes
  (e : small.Small) (weight : Std.U8) (words : Slice Std.U64) (a : Std.Usize)
  (len : Std.Usize) (planes : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  firm.sweep.add_planes_loop { start := 0#usize, «end» := e.m } weight words a
    len planes

/-- [seed_engine::firm::sweep::by_bits]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.by_bits_loop.body
  (e : small.Small) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (logs : firm.sweep.Logs)
  (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Logs ×
    (Slice Std.U64)) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some a =>
    let (logs1, weight) ←
      if i = 1#usize
      then do
           let weight1 ← Array.index_usize logs.exp a
           ok (logs, weight1)
      else do
           let weight1 ← 1#u8 <<< a
           ok (logs, weight1)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v
    let planes1 ← firm.sweep.add_planes e weight s a len planes
    ok (cont (iter1, logs1, planes1))

/-- [seed_engine::firm::sweep::by_bits]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.by_bits_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (logs : firm.sweep.Logs) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (len : Std.Usize)
  (planes : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, logs1, planes1) => firm.sweep.by_bits_loop.body e i z len
      iter1 logs1 planes1)
    (iter, logs, planes)

/-- [seed_engine::firm::sweep::by_bits]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.by_bits
  (e : small.Small) (logs : firm.sweep.Logs) (sums : firm.sweep.Sums)
  (len : Std.Usize) (planes : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) sums.words
  let i := alloc.vec.Vec.len v
  let i1 ← i / len
  firm.sweep.by_bits_loop { start := 0#usize, «end» := i1 } e logs
    sums.by_weight sums.words len planes

/-- [seed_engine::firm::sweep::weigh_short]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.weigh_short_loop.body
  (short : Slice Std.U32) (first : Std.Usize) (skip : Std.Usize)
  (weight : Std.U32) (third : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let «at» ← skip + i
    let i1 ← Slice.index_usize out i
    let i2 ← «at» % 3#usize
    let i3 ← i2 * third
    let i4 ← i3 + first
    let i5 ← «at» / 3#usize
    let i6 ← i4 + i5
    let i7 ← Slice.index_usize short i6
    let i8 ← fp.reduce i7
    let i9 ← fp.mul i8 weight
    let i10 ← fp.add i1 i9
    let s ← Slice.update out i i10
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::weigh_short]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.weigh_short_loop
  (iter : core.ops.range.Range Std.Usize) (short : Slice Std.U32)
  (first : Std.Usize) (skip : Std.Usize) (weight : Std.U32)
  (out : Slice Std.U32) (third : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.weigh_short_loop.body short first skip
      weight third iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::weigh_short]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.weigh_short
  (short : Slice Std.U32) (first : Std.Usize) (skip : Std.Usize)
  (weight : Std.U32) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len short
  let third ← i / 3#usize
  let i1 := Slice.len out
  firm.sweep.weigh_short_loop { start := 0#usize, «end» := i1 } short first
    skip weight out third

/-- [seed_engine::firm::sweep::weigh_long]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.weigh_long_loop.body
  (words : Slice Std.U64) (first : Std.Usize) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← first + i
    let i3 ← Slice.index_usize words i2
    let i4 ← fq.reduce_word i3
    let i5 ← mldsa.ring.mul i4 weight
    let i6 ← mldsa.ring.add i1 i5
    let s ← Slice.update out i i6
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::weigh_long]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.weigh_long_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (first : Std.Usize) (weight : Std.U32) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.weigh_long_loop.body words first weight
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::weigh_long]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.weigh_long
  (words : Slice Std.U64) (first : Std.Usize) (weight : Std.U32)
  (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  firm.sweep.weigh_long_loop { start := 0#usize, «end» := i } words first
    weight out

/-- [seed_engine::firm::sweep::weigh]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.weigh_loop.body
  (v : alloc.vec.Vec Std.Usize) (u : firm.sweep.Units) (sums : firm.sweep.Sums)
  (skip : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) (short : Bool) (weight : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Bool × Std.U32) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    if short
    then
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) sums.short
      let s := alloc.vec.Vec.deref v1
      let i ← d * sums.len
      let out1 ← firm.sweep.weigh_short s i skip weight out
      let (_, _, i1, _, _) := u
      let weight1 ← fp.mul weight i1
      ok (cont (iter1, out1, true, weight1))
    else
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) sums.words
      let s := alloc.vec.Vec.deref v1
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          0#usize
      let i1 ← d * i
      let out1 ← firm.sweep.weigh_long s i1 weight out
      let (_, i2, _, _, _) := u
      let weight1 ← mldsa.ring.mul weight i2
      ok (cont (iter1, out1, false, weight1))

/-- [seed_engine::firm::sweep::weigh]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.weigh_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (u : firm.sweep.Units) (sums : firm.sweep.Sums) (skip : Std.Usize)
  (out : Slice Std.U32) (short : Bool) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1, short1, weight1) => firm.sweep.weigh_loop.body v u sums
      skip iter1 out1 short1 weight1)
    (iter, out, short, weight)

/-- [seed_engine::firm::sweep::weigh]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.weigh
  (job : firm.sweep.Job) (sums : firm.sweep.Sums) (skip : Std.Usize)
  (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := alloc.vec.Vec.len job.lens
  firm.sweep.weigh_loop { start := 0#usize, «end» := i } job.lens job.step sums
    skip out (job.class = 2#usize) 1#u32

/-- [seed_engine::firm::sweep::reduced]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.reduced_loop.body
  (plain : Slice Std.U64) (skip : Std.Usize) (short : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← skip + i
    let x ← Slice.index_usize plain i1
    let i2 ← if short
             then fp.reduce_word x
             else fq.reduce_word x
    let s ← Slice.update out i i2
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::reduced]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (plain : Slice Std.U64)
  (skip : Std.Usize) (short : Bool) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.reduced_loop.body plain skip short iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::sweep::reduced]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.reduced
  (plain : Slice Std.U64) (skip : Std.Usize) (short : Bool)
  (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  firm.sweep.reduced_loop { start := 0#usize, «end» := i } plain skip short out

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::broad]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Drawn.broad_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (words : Array (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize)) (Array
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let (z1, index_mut_back) ← Array.index_mut_usize words 0#usize
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i
    let i2 ← lift (UScalar.cast .U64 i1)
    let v2 ← alloc.vec.Vec.push v i2
    let z2 := deref_mut_back v2
    let a := index_mut_back z2
    ok (cont (iter1, a))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::broad]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Drawn.broad_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (words : Array (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize) :
  Result (Array (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize)
  := do
  loop
    (fun (iter1, words1) => firm.sweep.Drawn.broad_loop0.body z iter1 words1)
    (iter, words)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::broad]: loop body 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Drawn.broad_loop1.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  (iter : core.ops.range.Range Std.Usize)
  (words : Array (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize)) (Array
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let (z1, index_mut_back) ← Array.index_mut_usize words 0#usize
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v1 i
    let i2 ← large.reduce_long i1
    let v2 ← alloc.vec.Vec.push v i2
    let z2 := deref_mut_back v2
    let a := index_mut_back z2
    ok (cont (iter1, a))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::broad]: loop 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Drawn.broad_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  (words : Array (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize) :
  Result (Array (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize)
  := do
  loop
    (fun (iter1, words1) => firm.sweep.Drawn.broad_loop1.body z iter1 words1)
    (iter, words)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::broad]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Drawn.broad
  (job : firm.sweep.Job) (sums : firm.sweep.Sums) :
  Result firm.sweep.Drawn
  := do
  let len ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      job.lens 0#usize
  let i ← 8#usize * len
  let v := alloc.vec.Vec.with_capacity Std.U64 i
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 := alloc.vec.Vec.with_capacity Std.U64 len
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) sums.short
  let i1 := alloc.vec.Vec.len v2
  let words ←
    firm.sweep.Drawn.broad_loop0 { start := 0#usize, «end» := i1 } sums.short
      (Array.make 2#usize [ z, z1 ])
  let (z2, index_mut_back) ← Array.index_mut_usize words 1#usize
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z2
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) sums.plain
  let s := alloc.vec.Vec.deref v4
  let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v3 s
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) sums.big
  let i2 := alloc.vec.Vec.len v6
  let z3 := deref_mut_back v5
  let a := index_mut_back z3
  let words1 ←
    firm.sweep.Drawn.broad_loop1 { start := 0#usize, «end» := i2 } sums.big a
  let z4 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U32)
  let z5 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U32)
  ok { len, words := words1, values := (Array.make 2#usize [ z4, z5 ]) }

/-- [seed_engine::firm::sweep::typed_large]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.typed_large_loop.body
  (all : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    large.Six)) (alloc.vec.Vec large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice large.Six)
        out i
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut s)
    let i1 ← 6#usize * i
    let i2 ← 6#usize * i
    let i3 ← i2 + 6#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        all { start := i1, «end» := i3 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
    let a := to_slice_mut_back s3
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::typed_large]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.typed_large_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec large.Six) :
  Result (alloc.vec.Vec large.Six)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.typed_large_loop.body all iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::typed_large]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.typed_large
  (ring : program.Ring) (all : alloc.vec.Vec Std.U64) : Result store.Data := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Large
  if b
  then ok (store.Data.Wide all)
  else
    let s ← large.Six.Insts.CoreDefaultDefault.default
    let i := alloc.vec.Vec.len all
    let i1 ← i / 6#usize
    let out ← alloc.vec.from_elem large.Six.Insts.CoreCloneClone s i1
    let i2 := alloc.vec.Vec.len out
    let out1 ←
      firm.sweep.typed_large_loop { start := 0#usize, «end» := i2 } all out
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) all
    ok (store.Data.Large out1)

/-- [seed_engine::firm::sweep::packed]: loop body 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.packed_loop0_loop0.body
  (planes : alloc.vec.Vec Std.U64) (lanes1 : Std.Usize) (each : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (one : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done one)
  | some c =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) one
    let i1 ← 256#usize * c
    let i2 ← 256#usize * c
    let i3 ← i2 + each
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i1, «end» := i3 }
    let i4 ← c * lanes1
    let i5 ← each * i
    let i6 ← i4 + i5
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) planes { start := i6 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := each }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s2
    let v1 := index_mut_back s3
    let one1 := deref_mut_back v1
    ok (cont (iter1, one1))

/-- [seed_engine::firm::sweep::packed]: loop 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.packed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (planes : alloc.vec.Vec Std.U64)
  (lanes1 : Std.Usize) (each : Std.Usize)
  (one : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (i : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, one1) => firm.sweep.packed_loop0_loop0.body planes lanes1 each
      i iter1 one1)
    (iter, one)

/-- [seed_engine::firm::sweep::packed]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.packed_loop0.body
  (i : Std.Usize) (planes : alloc.vec.Vec Std.U64) (z : alloc.vec.Vec lam.Lam)
  (lanes1 : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec lam.Lam)
  (one : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam) × (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (alloc.vec.Vec
    lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let one1 ←
      firm.sweep.packed_loop0_loop0 { start := 0#usize, «end» := i } planes
        lanes1 each one i1
    let s := alloc.vec.Vec.deref z
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) one1
    let s1 := alloc.vec.Vec.deref v
    let l ← lam.Lam.pack s s1 256#usize 0#usize 32#usize
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, out1, one1))

/-- [seed_engine::firm::sweep::packed]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.packed_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (planes : alloc.vec.Vec Std.U64) (z : alloc.vec.Vec lam.Lam)
  (lanes1 : Std.Usize) (out : alloc.vec.Vec lam.Lam) (each : Std.Usize)
  (one : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, out1, one1) => firm.sweep.packed_loop0.body i planes z lanes1
      each iter1 out1 one1)
    (iter, out, one)

/-- [seed_engine::firm::sweep::packed]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.packed
  (e : small.Small) (count : Std.Usize) (planes : alloc.vec.Vec Std.U64) :
  Result store.Data
  := do
  let z ← lam.Lam.basis e
  let i := alloc.vec.Vec.len planes
  let lanes1 ← i / e.m
  let out := alloc.vec.Vec.with_capacity lam.Lam count
  let count1 ← if count > 0#usize
               then ok count
               else ok 1#usize
  let each ← lanes1 / count1
  let i1 ← 256#usize * e.m
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let one ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let out1 ←
    firm.sweep.packed_loop0 { start := 0#usize, «end» := count } e.m planes z
      lanes1 out each one
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) planes
  ok (store.Data.L out1)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take_broad]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Drawn.take_broad_loop0.body
  («by» : Option firm.sweep.Units) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let u ← lift (core.option.Option.unwrap_or «by» firm.sweep.Units.ONE)
    let (_, _, _, _, i2) := u
    let i3 ← large.mul i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take_broad]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Drawn.take_broad_loop0
  (iter : core.ops.range.Range Std.Usize) («by» : Option firm.sweep.Units)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.Drawn.take_broad_loop0.body «by» iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take_broad]: loop body 2:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Drawn.take_broad_loop1_loop0.body
  (i : Std.Usize) («at» : Std.Usize)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (lanes1 : Std.Usize)
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some c =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) part
    let i1 ← c * lanes1
    let i2 ← c + 1#usize
    let i3 ← i2 * lanes1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i1, «end» := i3 }
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let i4 ← c * i
    let i5 ← i4 + «at»
    let i6 ← d * lanes1
    let i7 ← i5 + i6
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) v1 { start := i7 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := lanes1 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s2
    let v2 := index_mut_back s3
    let part1 := deref_mut_back v2
    ok (cont (iter1, part1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take_broad]: loop 2:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Drawn.take_broad_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) («at» : Std.Usize)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (lanes1 : Std.Usize)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (d : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, part1) => firm.sweep.Drawn.take_broad_loop1_loop0.body i «at»
      words lanes1 d iter1 part1)
    (iter, part)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take_broad]: loop body 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Drawn.take_broad_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.U8) («at» : Std.Usize)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (columns : Array (Array Std.U64 8#usize) 8#usize) (lanes1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (alloc.vec.Vec
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let part1 ←
      firm.sweep.Drawn.take_broad_loop1_loop0 { start := 0#usize, «end» := i1 }
        i «at» words lanes1 part d
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) part1
    let s1 := alloc.vec.Vec.deref v
    let a ← Array.index_usize columns d
    let s2 ← gr.add_scaled { m := i1, low := i2 } s s1 a 32#usize
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1, part1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take_broad]: loop 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Drawn.take_broad_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.U8) («at» : Std.Usize)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (columns : Array (Array Std.U64 8#usize) 8#usize) (lanes1 : Std.Usize)
  (out : alloc.vec.Vec Std.U64)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1, part1) => firm.sweep.Drawn.take_broad_loop1.body i i1 i2
      «at» words columns lanes1 iter1 out1 part1)
    (iter, out, part)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take_broad]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Drawn.take_broad
  (self : firm.sweep.Drawn) (e : small.Small)
  (t : (program.Ring × Std.Usize × Bool)) («at» : Std.Usize)
  («by» : Option firm.sweep.Units) :
  Result store.Data
  := do
  let (ring, count, wide) := t
  let b := core.option.Option.is_none «by»
  let i ← lift (UScalar.cast_fromBool .Usize b)
  let words ← Array.index_usize self.words i
  let len ← firm.sweep.row e ring count wide
  let (i1, _) ← firm.sweep.class ring
  if i1 = 4#usize
  then
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let i2 ← «at» + len
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        v { start := «at», «end» := i2 }
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let out1 ←
      firm.sweep.Drawn.take_broad_loop0 { start := 0#usize, «end» := len } «by»
        out
    firm.sweep.typed_large ring out1
  else
    match «by» with
    | none =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) words
      let i2 ← «at» + len
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) v { start := «at», «end» := i2 }
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
      ok (store.Data.Wide v1)
    | some by1 =>
      let (e1, parts) ← if wide
                        then ok (e, e.m)
                        else ok (e, 1#usize)
      let (_, _, _, a, _) := by1
      let columns ← gr.columns e1 a
      let lanes1 ← len / parts
      let i2 ← e1.m * lanes1
      let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
      let i3 ← e1.m * lanes1
      let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
      let part ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
      let out1 ←
        firm.sweep.Drawn.take_broad_loop1 { start := 0#usize, «end» := parts }
          self.len e1.m e1.low «at» words columns lanes1 out part
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
      let s1 ← lifts.cut s 32#usize
      match ring with
      | program.Ring.Bit =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.Residue =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.K =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.F =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.Z _ =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.L _ =>
        let out2 := deref_mut_back s1
        firm.sweep.packed e1 count out2
      | program.Ring.P =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.Six =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.Short =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.P26 =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.Large =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)
      | program.Ring.Large6 =>
        let out2 := deref_mut_back s1
        ok (store.Data.Wide out2)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::new]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Drawn.new
  (e : small.Small) (logs : firm.sweep.Logs) (job : firm.sweep.Job)
  (sums : firm.sweep.Sums) :
  Result firm.sweep.Drawn
  := do
  if job.class > 2#usize
  then firm.sweep.Drawn.broad job sums
  else
    let len ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        job.lens 0#usize
    let own ← lift (UScalar.cast_fromBool .Usize job.own)
    let (words, values) ←
      if job.class = 0#usize
      then ok (len, 0#usize)
      else ok (0#usize, len)
    let i ← e.m * words
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let planes ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sums.plain
    let i1 ← own * words
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) v1 { «end» := i1 }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let plain ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v2
    let v3 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 values
    let weighed ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
    let i2 ← own * values
    let v4 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
    let values1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v4
    let planes1 ←
      if job.class = 0#usize
      then
        do
        let (v5, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) planes
        let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v5)
        let s2 ← firm.sweep.by_bits e logs sums len s1
        let v6 := deref_mut_back1 s2
        ok (deref_mut_back v6)
      else ok planes
    let (short, skip) ←
      if job.class = 2#usize
      then do
           let skip1 ← job.at % 3#usize
           ok (true, skip1)
      else ok (false, 0#usize)
    let (v5, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) weighed
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v5)
    let s2 ← firm.sweep.weigh job sums skip s1
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sums.plain
    let s3 := alloc.vec.Vec.deref v6
    let (v7, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) values1
    let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v7)
    let s5 ← firm.sweep.reduced s3 skip short s4
    let v8 := deref_mut_back1 s2
    let weighed1 := deref_mut_back v8
    let v9 := deref_mut_back3 s5
    let values2 := deref_mut_back2 v9
    ok
      {
        len,
        words := (Array.make 2#usize [ planes1, plain ]),
        values := (Array.make 2#usize [ weighed1, values2 ])
      }

/-- [seed_engine::firm::sweep::typed]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.typed_loop.body
  (all : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (f : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some i =>
    let (f1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) f i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut f1)
    let i1 ← fq.DEGREE * i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) all { start := i1 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s1
        { «end» := fq.DEGREE }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
    let a := to_slice_mut_back s3
    let f2 := index_mut_back a
    ok (cont (iter1, f2))

/-- [seed_engine::firm::sweep::typed]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.typed_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32)
  (f : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, f1) => firm.sweep.typed_loop.body all iter1 f1)
    (iter, f)

/-- [seed_engine::firm::sweep::typed]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.typed
  (ring : program.Ring) (all : alloc.vec.Vec Std.U32) : Result store.Data := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Residue
  if b
  then ok (store.Data.Residues all)
  else
    let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Short
    if b1
    then ok (store.Data.Residues all)
    else
      let b2 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.P26
      if b2
      then
        let s := alloc.vec.Vec.deref all
        let v ← fp.elements s
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) all
        ok (store.Data.P v)
      else
        let b3 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.F
        if b3
        then
          let i := alloc.vec.Vec.len all
          let i1 ← i / fq.DEGREE
          let f ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i1
          let i2 := alloc.vec.Vec.len f
          let f1 ←
            firm.sweep.typed_loop { start := 0#usize, «end» := i2 } all f
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) all
          ok (store.Data.F f1)
        else
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) all
          ok (store.Data.P (alloc.vec.Vec.new fp.P))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Drawn.take_loop0.body
  (kind : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (scale : firm.sweep.Units) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Units ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (i1, i2, i3, a, i4, i5) ←
      if kind = 2#usize
      then
        do
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            out i
        let (i7, i8, i9, a1, i10) := scale
        let i11 ← fp.mul i6 i9
        ok (i7, i8, i9, a1, i10, i11)
      else
        do
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            out i
        let (i7, i8, i9, a1, i10) := scale
        let i11 ← mldsa.ring.mul i6 i8
        ok (i7, i8, i9, a1, i10, i11)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i5
    ok (cont (iter1, (i1, i2, i3, a, i4), out1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Drawn.take_loop0
  (iter : core.ops.range.Range Std.Usize) (scale : firm.sweep.Units)
  (kind : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, scale1, out1) => firm.sweep.Drawn.take_loop0.body kind iter1
      scale1 out1)
    (iter, scale, out)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take]: loop body 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Drawn.take_loop1.body
  (i : Std.Usize) (e : small.Small) («at» : Std.Usize)
  (scale : firm.sweep.Units)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (m : Std.Usize)
  (z : Array k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let s := alloc.vec.Vec.deref v
    let i2 ← 4#usize * i1
    let i3 ← «at» + i2
    let k1 ← k.pack z m s i i3
    let (i4, _, _, _, _) := scale
    let k2 ← k.K.embed e i4
    let k3 ← k.K.times k1 k2
    let out1 ← alloc.vec.Vec.push out k3
    ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take]: loop 1:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Drawn.take_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (e : small.Small)
  («at» : Std.Usize) (scale : firm.sweep.Units)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (m : Std.Usize)
  (out : alloc.vec.Vec k.K) (z : Array k.K 8#usize) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.Drawn.take_loop1.body i e «at» scale words
      m z iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take]: loop body 2:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Drawn.take_loop2.body
  (i : Std.Usize) (e : small.Small) (count : Std.Usize) («at» : Std.Usize)
  (scale : firm.sweep.Units)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (m : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (wide : Bool)
  (out : alloc.vec.Vec Std.U64)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.U64) × (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (alloc.vec.Vec
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    if wide
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) words
      let i1 ← c * i
      let i2 ← i1 + «at»
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U64) v { start := i2 }
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) part
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s2 ← firm.sweep.planes m count s s1
      let (s3, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out)
      let v2 := deref_mut_back1 s2
      let part1 := deref_mut_back v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) part1
      let s4 := alloc.vec.Vec.deref v3
      let (i3, _, _, _, _) := scale
      let i4 ← 1#u8 <<< c
      let i5 ← small.Small.mul e i3 i4
      let s5 ← small.Small.add_scaled e s3 s4 w i5
      let out1 := deref_mut_back2 s5
      ok (cont (iter1, true, out1, part1))
    else
      let i1 ← c * w
      let i2 ← c + 1#usize
      let i3 ← i2 * w
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) out { start := i1, «end» := i3 }
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) words
      let i4 ← c * i
      let i5 ← i4 + «at»
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U64) v { start := i5 }
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
          { «end» := w }
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s2
      let out1 := index_mut_back s3
      ok (cont (iter1, false, out1, part))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take]: loop 2:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Drawn.take_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (e : small.Small)
  (count : Std.Usize) («at» : Std.Usize) (wide : Bool)
  (scale : firm.sweep.Units)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (m : Std.Usize)
  (w : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, wide1, out1, part1) => firm.sweep.Drawn.take_loop2.body i e
      count «at» scale words m w iter1 wide1 out1 part1)
    (iter, wide, out, part)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Drawn}::take]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Drawn.take
  (self : firm.sweep.Drawn) (e : small.Small)
  (t : (program.Ring × Std.Usize × Bool)) («at» : Std.Usize)
  (scale : Option firm.sweep.Units) :
  Result store.Data
  := do
  let (ring, count, wide) := t
  let (i, _) ← firm.sweep.class ring
  if i > 2#usize
  then firm.sweep.Drawn.take_broad self e t «at» scale
  else
    let b := core.option.Option.is_none scale
    let plain ← lift (UScalar.cast_fromBool .Usize b)
    let scale1 ← lift (core.option.Option.unwrap_or scale firm.sweep.Units.ONE)
    let (kind, _) ← firm.sweep.class ring
    let words ← Array.index_usize self.words plain
    let (e1, m) ← if plain = 1#usize
                  then ok (e, 1#usize)
                  else ok (e, e.m)
    let w ← core.num.Usize.div_ceil count 64#usize
    if kind > 0#usize
    then
      let z ← Array.index_usize self.values plain
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z
      let i1 ← firm.sweep.row e1 ring count false
      let i2 ← «at» + i1
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v { start := «at», «end» := i2 }
      let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      let i3 := alloc.vec.Vec.len out
      let out1 ←
        firm.sweep.Drawn.take_loop0 { start := 0#usize, «end» := i3 } scale1
          kind out
      firm.sweep.typed ring out1
    else
      let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.K
      if b1
      then
        let out := alloc.vec.Vec.with_capacity k.K count
        let z ← k.K.powers e1
        let out1 ←
          firm.sweep.Drawn.take_loop1 { start := 0#usize, «end» := count }
            self.len e1 «at» scale1 words m out z
        ok (store.Data.K out1)
      else
        let i1 ← m * w
        let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
        let i2 ← m * w
        let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
        let part ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
        let out1 ←
          firm.sweep.Drawn.take_loop2 { start := 0#usize, «end» := m } 
            self.len e1 count «at» wide scale1 words m w out part
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
        let s1 ← firm.sweep.clear count s
        let out2 := deref_mut_back s1
        ok (store.Data.Words out2)

/-- [seed_engine::firm::sweep::reduce_short]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.reduce_short_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k1 =>
    let i ← Slice.index_usize x k1
    let i1 ← fp.reduce i
    let s ← Slice.update x k1 i1
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::reduce_short]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.reduce_short_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => firm.sweep.reduce_short_loop.body iter1 x1)
    (iter, x)

/-- [seed_engine::firm::sweep::reduce_short]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.reduce_short
  (x : Slice Std.U32) (len : Std.Usize) : Result (Slice Std.U32) := do
  firm.sweep.reduce_short_loop { start := 0#usize, «end» := len } x

/-- [seed_engine::firm::sweep::reduce_words]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.reduce_words_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k1 =>
    let i ← Slice.index_usize x k1
    let i1 ← fq.reduce_word i
    let i2 ← lift (UScalar.cast .U64 i1)
    let s ← Slice.update x k1 i2
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::reduce_words]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.reduce_words_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => firm.sweep.reduce_words_loop.body iter1 x1)
    (iter, x)

/-- [seed_engine::firm::sweep::reduce_words]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.reduce_words
  (x : Slice Std.U64) (len : Std.Usize) : Result (Slice Std.U64) := do
  firm.sweep.reduce_words_loop { start := 0#usize, «end» := len } x

/-- [seed_engine::firm::sweep::reduce_big]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.reduce_big_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k1 =>
    let i ← Slice.index_usize x k1
    let i1 ← large.reduce_long i
    let i2 ← lift (UScalar.cast .U128 i1)
    let s ← Slice.update x k1 i2
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::reduce_big]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.reduce_big_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, x1) => firm.sweep.reduce_big_loop.body iter1 x1)
    (iter, x)

/-- [seed_engine::firm::sweep::reduce_big]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.reduce_big (x : Slice Std.U128) : Result (Slice Std.U128) := do
  let i := Slice.len x
  firm.sweep.reduce_big_loop { start := 0#usize, «end» := i } x

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Sums}::new]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Sums.new
  (e : small.Small) (logs : firm.sweep.Logs) (job : firm.sweep.Job) :
  Result firm.sweep.Sums
  := do
  let rows := alloc.vec.Vec.len job.lens
  let len ←
    if job.class = 2#usize
    then
      do
      let i ← job.at % 3#usize
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          job.lens 0#usize
      let i2 ← i + i1
      core.num.Usize.div_ceil i2 3#usize
    else
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        job.lens 0#usize
  let i ← len * logs.order
  let i1 ← firm.sweep.BY_WEIGHT
  let (e1, by_weight, first) ←
    if i <= i1
    then ok (e, true, logs.order)
    else ok (e, false, e.m)
  let i2 ←
    Array.index_usize
      (Array.make 5#usize [ first, rows, 0#usize, 0#usize, 0#usize ]) 
      job.class
  let i3 ← i2 * len
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let words ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i4 ← 3#usize * rows
  let i5 ←
    Array.index_usize
      (Array.make 5#usize [ 0#usize, 0#usize, i4, e1.m, 0#usize ]) job.class
  let i6 ← i5 * len
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i6
  let short ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let i7 ← lift (UScalar.cast_fromBool .Usize job.own)
  let i8 ←
    Array.index_usize
      (Array.make 5#usize [ 1#usize, 1#usize, 3#usize, 1#usize, 0#usize ])
      job.class
  let i9 ← i7 * i8
  let i10 ← i9 * len
  let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i10
  let plain ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v2
  let i11 ← lift (UScalar.cast_fromBool .Usize (job.class = 4#usize))
  let i12 ← i11 * len
  let v3 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i12
  let big ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U128.Insts.ZeroizeDefaultIsZeroes)) v3
  let i13 ← lift (UScalar.cast_fromBool .Usize by_weight)
  ok { len, by_weight := i13, words, short, plain, big }

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Sums}::reduce]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Sums.reduce
  (self : firm.sweep.Sums) («class» : Std.Usize) (long1 : Bool) :
  Result firm.sweep.Sums
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.short
  let short := alloc.vec.Vec.len v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.words
  let words := alloc.vec.Vec.len v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.short
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  if «class» = 2#usize
  then
    let s1 ← firm.sweep.reduce_short s short
    let (v3, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.words
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
    if long1
    then
      if «class» = 1#usize
      then
        let s3 ← firm.sweep.reduce_words s2 words
        let v4 := deref_mut_back3 s3
        let z := deref_mut_back2 v4
        let v5 := deref_mut_back1 s1
        let z1 := deref_mut_back v5
        ok { self with words := z, short := z1 }
      else
        let s3 ← firm.sweep.reduce_words s2 0#usize
        let v4 := deref_mut_back3 s3
        let z := deref_mut_back2 v4
        let v5 := deref_mut_back1 s1
        let z1 := deref_mut_back v5
        ok { self with words := z, short := z1 }
    else
      let s3 ← firm.sweep.reduce_words s2 0#usize
      let v4 := deref_mut_back3 s3
      let z := deref_mut_back2 v4
      let v5 := deref_mut_back1 s1
      let z1 := deref_mut_back v5
      ok { self with words := z, short := z1 }
  else
    let s1 ← firm.sweep.reduce_short s 0#usize
    let (v3, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.words
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
    if long1
    then
      if «class» = 1#usize
      then
        let s3 ← firm.sweep.reduce_words s2 words
        let v4 := deref_mut_back3 s3
        let z := deref_mut_back2 v4
        let v5 := deref_mut_back1 s1
        let z1 := deref_mut_back v5
        ok { self with words := z, short := z1 }
      else
        let s3 ← firm.sweep.reduce_words s2 0#usize
        let v4 := deref_mut_back3 s3
        let z := deref_mut_back2 v4
        let v5 := deref_mut_back1 s1
        let z1 := deref_mut_back v5
        ok { self with words := z, short := z1 }
    else
      let s3 ← firm.sweep.reduce_words s2 0#usize
      let v4 := deref_mut_back3 s3
      let z := deref_mut_back2 v4
      let v5 := deref_mut_back1 s1
      let z1 := deref_mut_back v5
      ok { self with words := z, short := z1 }

/-- [seed_engine::firm::sweep::reduce]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.reduce_loop.body
  (jobs : Slice firm.sweep.Job) (long1 : Bool)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice firm.sweep.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    firm.sweep.Sums)) (Slice firm.sweep.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (s, index_mut_back) ← Slice.index_mut_usize sums i
    let j ← Slice.index_usize jobs i
    let s1 ← firm.sweep.Sums.reduce s j.class long1
    let s2 := index_mut_back s1
    ok (cont (iter1, s2))

/-- [seed_engine::firm::sweep::reduce]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (jobs : Slice firm.sweep.Job)
  (sums : Slice firm.sweep.Sums) (long1 : Bool) :
  Result (Slice firm.sweep.Sums)
  := do
  loop
    (fun (iter1, sums1) => firm.sweep.reduce_loop.body jobs long1 iter1 sums1)
    (iter, sums)

/-- [seed_engine::firm::sweep::reduce]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.reduce
  (jobs : Slice firm.sweep.Job) (sums : Slice firm.sweep.Sums) (long1 : Bool) :
  Result (Slice firm.sweep.Sums)
  := do
  let i := Slice.len jobs
  firm.sweep.reduce_loop { start := 0#usize, «end» := i } jobs sums long1

/-- [seed_engine::firm::sweep::reduce_large]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.reduce_large_loop.body
  (iter : core.ops.range.Range Std.Usize) (sums : Slice firm.sweep.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    firm.sweep.Sums)) (Slice firm.sweep.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (s, index_mut_back) ← Slice.index_mut_usize sums i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) s.big
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 ← firm.sweep.reduce_big s1
    let v1 := deref_mut_back1 s2
    let z := deref_mut_back v1
    let s3 := index_mut_back { s with big := z }
    ok (cont (iter1, s3))

/-- [seed_engine::firm::sweep::reduce_large]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.reduce_large_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice firm.sweep.Sums) :
  Result (Slice firm.sweep.Sums)
  := do
  loop
    (fun (iter1, sums1) => firm.sweep.reduce_large_loop.body iter1 sums1)
    (iter, sums)

/-- [seed_engine::firm::sweep::reduce_large]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.reduce_large
  (sums : Slice firm.sweep.Sums) (count : Std.Usize) :
  Result (Slice firm.sweep.Sums)
  := do
  firm.sweep.reduce_large_loop { start := 0#usize, «end» := count } sums

/-- [seed_engine::firm::sweep::empty]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.empty_loop.body
  (e : small.Small) (logs : firm.sweep.Logs) (jobs : Slice firm.sweep.Job)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec firm.sweep.Sums) (most : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Sums) × Std.Usize) ((alloc.vec.Vec firm.sweep.Sums) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, most))
  | some i =>
    let j ← Slice.index_usize jobs i
    let one ← firm.sweep.Sums.new e logs j
    let j1 ← Slice.index_usize jobs i
    let i1 ← lift (UScalar.cast_fromBool .Usize (j1.class > 2#usize))
    let i2 ← i1 * one.len
    let most1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize most i2
    let sums1 ← alloc.vec.Vec.push sums one
    ok (cont (iter1, sums1, most1))

/-- [seed_engine::firm::sweep::empty]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.empty_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (logs : firm.sweep.Logs) (jobs : Slice firm.sweep.Job)
  (sums : alloc.vec.Vec firm.sweep.Sums) (most : Std.Usize) :
  Result ((alloc.vec.Vec firm.sweep.Sums) × Std.Usize)
  := do
  loop
    (fun (iter1, sums1, most1) => firm.sweep.empty_loop.body e logs jobs iter1
      sums1 most1)
    (iter, sums, most)

/-- [seed_engine::firm::sweep::empty]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.empty
  (e : small.Small) (logs : firm.sweep.Logs) (jobs : Slice firm.sweep.Job) :
  Result ((alloc.vec.Vec firm.sweep.Sums) × Std.Usize)
  := do
  let i := Slice.len jobs
  firm.sweep.empty_loop { start := 0#usize, «end» := i } e logs jobs
    (alloc.vec.Vec.new firm.sweep.Sums) 0#usize

/-- [seed_engine::firm::sweep::broads]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.broads_loop.body
  (e : small.Small) (tables : Slice firm.sweep.Table)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.sweep.Broad) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Broad)) (alloc.vec.Vec firm.sweep.Broad))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let t ← Slice.index_usize tables k1
    let b ← firm.sweep.Broad.new e t
    let out1 ← alloc.vec.Vec.push out b
    ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::broads]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.broads_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (tables : Slice firm.sweep.Table) (out : alloc.vec.Vec firm.sweep.Broad) :
  Result (alloc.vec.Vec firm.sweep.Broad)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.broads_loop.body e tables iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::broads]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.broads
  (e : small.Small) (tables : Slice firm.sweep.Table) (count : Std.Usize) :
  Result (alloc.vec.Vec firm.sweep.Broad)
  := do
  firm.sweep.broads_loop { start := 0#usize, «end» := count } e tables
    (alloc.vec.Vec.new firm.sweep.Broad)

/-- [seed_engine::firm::sweep::count_up]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.count_up_loop.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize))) (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some b =>
    let i ← first + b
    let i1 ← lift (UScalar.cast .U128 i)
    let a ← lift (core.num.U128.to_le_bytes i1)
    let numbers1 ← alloc.vec.Vec.push numbers a
    ok (cont (iter1, numbers1))

/-- [seed_engine::firm::sweep::count_up]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.count_up_loop
  (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec (Array Std.U8 16#usize)) (first : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, numbers1) => firm.sweep.count_up_loop.body first iter1
      numbers1)
    (iter, numbers)

/-- [seed_engine::firm::sweep::count_up]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.count_up
  (numbers : alloc.vec.Vec (Array Std.U8 16#usize)) (first : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  firm.sweep.count_up_loop { start := 0#usize, «end» := count } numbers first

/-- [seed_engine::firm::sweep::counted]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.counted_loop.body
  (ranges : Slice firm.sweep.Range) (iter : core.ops.range.Range Std.Usize)
  (room : Std.Usize) (numbers : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec (Array Std.U8 16#usize))) ((alloc.vec.Vec (Array Std.U8
    16#usize)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numbers, room))
  | some k1 =>
    let r ← Slice.index_usize ranges k1
    let room1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize room r.count
    let r1 ← Slice.index_usize ranges k1
    let r2 ← Slice.index_usize ranges k1
    let numbers1 ← firm.sweep.count_up numbers r1.first r2.count
    ok (cont (iter1, room1, numbers1))

/-- [seed_engine::firm::sweep::counted]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.counted_loop
  (iter : core.ops.range.Range Std.Usize) (ranges : Slice firm.sweep.Range)
  (room : Std.Usize) (numbers : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result ((alloc.vec.Vec (Array Std.U8 16#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, room1, numbers1) => firm.sweep.counted_loop.body ranges iter1
      room1 numbers1)
    (iter, room, numbers)

/-- [seed_engine::firm::sweep::counted]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.counted
  (ranges : Slice firm.sweep.Range) (room : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 16#usize)) × Std.Usize)
  := do
  let i := Slice.len ranges
  firm.sweep.counted_loop { start := 0#usize, «end» := i } ranges room
    (alloc.vec.Vec.new (Array Std.U8 16#usize))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Layout}::new]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Layout.new_loop.body
  (jobs : Slice firm.sweep.Job) (iter : core.ops.range.Range Std.Usize)
  (by_t : alloc.vec.Vec (alloc.vec.Vec firm.sweep.Range))
  (numbers : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 16#usize)))
  (room : Std.Usize) (all : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec firm.sweep.Range)) × (alloc.vec.Vec (alloc.vec.Vec (Array
    Std.U8 16#usize))) × Std.Usize × Std.Usize) ((alloc.vec.Vec (alloc.vec.Vec
    firm.sweep.Range)) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    16#usize))) × Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (by_t, numbers, room, all))
  | some t =>
    let here ← firm.sweep.ranges jobs t
    let s := alloc.vec.Vec.deref here
    let (these, most) ← firm.sweep.counted s room
    let i := alloc.vec.Vec.len these
    let all1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize all i
    let by_t1 ← alloc.vec.Vec.push by_t here
    let numbers1 ← alloc.vec.Vec.push numbers these
    ok (cont (iter1, by_t1, numbers1, most, all1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Layout}::new]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Layout.new_loop
  (iter : core.ops.range.Range Std.Usize) (jobs : Slice firm.sweep.Job)
  (by_t : alloc.vec.Vec (alloc.vec.Vec firm.sweep.Range))
  (numbers : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 16#usize)))
  (room : Std.Usize) (all : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec firm.sweep.Range)) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U8 16#usize))) × Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, by_t1, numbers1, room1, all1) =>
      firm.sweep.Layout.new_loop.body jobs iter1 by_t1 numbers1 room1 all1)
    (iter, by_t, numbers, room, all)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Layout}::new]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Layout.new
  (jobs : Slice firm.sweep.Job) (count : Std.Usize) :
  Result firm.sweep.Layout
  := do
  let (by_t, numbers, room, all) ←
    firm.sweep.Layout.new_loop { start := 0#usize, «end» := count } jobs
      (alloc.vec.Vec.new (alloc.vec.Vec firm.sweep.Range)) (alloc.vec.Vec.new
      (alloc.vec.Vec (Array Std.U8 16#usize))) 0#usize 0#usize
  ok { by_t, numbers, room, all }

/-- [seed_engine::firm::sweep::serves]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.serves_loop.body
  (jobs : Slice firm.sweep.Job) (set : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some i =>
    let j ← Slice.index_usize jobs i
    let b ← program.Family.holds j.family set
    ok (cont (iter1, holds || b))

/-- [seed_engine::firm::sweep::serves]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.serves_loop
  (iter : core.ops.range.Range Std.Usize) (jobs : Slice firm.sweep.Job)
  (set : Std.U32) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => firm.sweep.serves_loop.body jobs set iter1 holds1)
    (iter, holds)

/-- [seed_engine::firm::sweep::serves]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.serves
  (jobs : Slice firm.sweep.Job) (set : Std.U32) : Result Bool := do
  let i := Slice.len jobs
  firm.sweep.serves_loop { start := 0#usize, «end» := i } jobs set false

/-- [seed_engine::firm::sweep::used]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.used_loop.body
  (v : alloc.vec.Vec Std.U32) (jobs : Slice firm.sweep.Job)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    let b ← firm.sweep.serves jobs i
    if b
    then let out1 ← alloc.vec.Vec.push out «at»
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::sweep::used]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.used_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (jobs : Slice firm.sweep.Job) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.used_loop.body v jobs iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::used]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.used
  (keys1 : keys.Keys) (jobs : Slice firm.sweep.Job) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len keys1.sets
  firm.sweep.used_loop { start := 0#usize, «end» := i } keys1.sets jobs
    (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::firm::sweep::at_once]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.at_once_loop.body
  (meets : Std.U32) (jobs : Slice firm.sweep.Job)
  (iter : core.ops.range.Range Std.Usize) (once : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done once)
  | some i =>
    let b : Bool ←
      if meets != 0#u32
      then ok true
      else
        do
        let j ← Slice.index_usize jobs i
        let j1 ← Slice.index_usize jobs 0#usize
        program.Family.Insts.CoreCmpPartialEqFamily.eq j.family j1.family
    ok (cont (iter1, once && b))

/-- [seed_engine::firm::sweep::at_once]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.at_once_loop
  (iter : core.ops.range.Range Std.Usize) (meets : Std.U32)
  (jobs : Slice firm.sweep.Job) (once : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, once1) => firm.sweep.at_once_loop.body meets jobs iter1 once1)
    (iter, once)

/-- [seed_engine::firm::sweep::at_once]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.at_once
  (long1 : keys.Long) (meets : Std.U32) (jobs : Slice firm.sweep.Job) :
  Result Bool
  := do
  let once ← keys.Long.Insts.CoreCmpPartialEqLong.eq long1 keys.Long.Aes
  let i := Slice.len jobs
  firm.sweep.at_once_loop { start := 0#usize, «end» := i } meets jobs once

/-- [seed_engine::firm::sweep::{impl core::clone::Clone for seed_engine::firm::sweep::Visit}::clone]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Visit.Insts.CoreCloneClone.clone
  (self : firm.sweep.Visit) : Result firm.sweep.Visit := do
  ok self

/-- Trait implementation: [seed_engine::firm::sweep::{impl core::clone::Clone for seed_engine::firm::sweep::Visit}]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.Visit.Insts.CoreCloneClone : core.clone.Clone firm.sweep.Visit
  := {
  clone := firm.sweep.Visit.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::sweep::{impl core::marker::Copy for seed_engine::firm::sweep::Visit}]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.Visit.Insts.CoreMarkerCopy : core.marker.Copy firm.sweep.Visit
  := {
  cloneInst := firm.sweep.Visit.Insts.CoreCloneClone
}

/-- [seed_engine::firm::sweep::weights]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.weights_loop.body
  (tables : Slice firm.sweep.Table) (set : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Std.Usize × Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Std.Usize ×
    Std.U32 × Std.U32))) (Slice (Std.Usize × Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let t ← Slice.index_usize tables k1
    let t1 ← firm.sweep.Table.of t set
    let s ← Slice.update out k1 t1
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::weights]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.weights_loop
  (iter : core.ops.range.Range Std.Usize) (tables : Slice firm.sweep.Table)
  (set : Std.U32) (out : Slice (Std.Usize × Std.U32 × Std.U32)) :
  Result (Slice (Std.Usize × Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, out1) => firm.sweep.weights_loop.body tables set iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::weights]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.weights
  (tables : Slice firm.sweep.Table) (set : Std.U32)
  (out : Slice (Std.Usize × Std.U32 × Std.U32)) :
  Result (Slice (Std.Usize × Std.U32 × Std.U32))
  := do
  let i := Slice.len tables
  firm.sweep.weights_loop { start := 0#usize, «end» := i } tables set out

/-- [seed_engine::firm::sweep::far]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.far_loop.body
  (e : small.Small) (broad : Slice firm.sweep.Broad) (set : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice ((Array Std.U64 8#usize) × Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice ((Array
    Std.U64 8#usize) × Std.U64))) (Slice ((Array Std.U64 8#usize) × Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let b ← Slice.index_usize broad k1
    let p ← firm.sweep.Broad.of b e set
    let s ← Slice.update out k1 p
    ok (cont (iter1, s))

/-- [seed_engine::firm::sweep::far]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.far_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (broad : Slice firm.sweep.Broad) (set : Std.U32)
  (out : Slice ((Array Std.U64 8#usize) × Std.U64)) :
  Result (Slice ((Array Std.U64 8#usize) × Std.U64))
  := do
  loop
    (fun (iter1, out1) => firm.sweep.far_loop.body e broad set iter1 out1)
    (iter, out)

/-- [seed_engine::firm::sweep::far]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.far
  (e : small.Small) (broad : Slice firm.sweep.Broad) (set : Std.U32)
  (out : Slice ((Array Std.U64 8#usize) × Std.U64)) :
  Result (Slice ((Array Std.U64 8#usize) × Std.U64))
  := do
  let i := Slice.len broad
  firm.sweep.far_loop { start := 0#usize, «end» := i } e broad set out

/-- [seed_engine::firm::sweep::cipher]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.cipher
  (long1 : keys.Long) (key : Array Std.U8 64#usize) :
  Result (Option ext.Cipher)
  := do
  let b ← keys.Long.Insts.CoreCmpPartialEqLong.eq long1 keys.Long.Aes
  if b
  then
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) key
        { «end» := 32#usize }
    let c ← ext.Cipher.new s
    ok (some c)
  else ok none

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::pour]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Work.pour
  (self : firm.sweep.Work) (read : Bool) (range : firm.sweep.Range)
  (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize) :
  Result firm.sweep.Work
  := do
  if read
  then ok self
  else
    match cipher with
    | none =>
      let (r, f) ←
        long.Reader.pour firm.sweep.Fill.Insts.Seed_engineExtSink self.reader
          key range.first range.count self.bytes
      ok { self with reader := r, bytes := f }
    | some c =>
      let i ← lift (UScalar.cast .U64 range.first)
      let f ←
        ext.Cipher.pour firm.sweep.Fill.Insts.Seed_engineExtSink c i
          range.count self.bytes
      ok { self with bytes := f }

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::words]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Work.words
  (self : firm.sweep.Work) (course : firm.sweep.Course) (job : firm.sweep.Job)
  (v : firm.sweep.Visit) :
  Result firm.sweep.Work
  := do
  let (log, _, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      Std.U32 × Std.U32)) self.weights job.table
  let i ← 2#usize * v.first
  let i1 ← job.at - i
  let i2 ← 8#usize * i1
  let «from» ← v.skip + i2
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      firm.sweep.Sums) self.sums v.i
  let z := self.bytes
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
  let s1 := alloc.vec.Vec.deref v1
  let s2 ← core.slice.SliceArray.as_flattened s1
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s2
      { start := «from» }
  let s4 ← firm.sweep.add_words course.logs job s s3 v.t log
  let v2 := index_mut_back s4
  ok { self with sums := v2 }

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::broad]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Work.broad
  (self : firm.sweep.Work) (course : firm.sweep.Course) (job : firm.sweep.Job)
  (v : firm.sweep.Visit) (key : Array Std.U8 64#usize) :
  Result firm.sweep.Work
  := do
  let each ← Array.index_usize firm.sweep.EACH job.class
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U64
      8#usize) × Std.U64)) self.far job.table
  let z := self.bytes
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
  let s := alloc.vec.Vec.deref v1
  let s1 ← core.slice.SliceArray.as_flattened s
  let i ← 16#usize / each
  let i1 ← each * v.first
  let i2 ← job.at - i1
  let i3 ← i * i2
  let i4 ← v.skip + i3
  let «from» ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s1
      { start := i4 }
  if job.class = 4#usize
  then
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        firm.sweep.Sums) self.sums v.i
    let (_, i5) := weight
    let s3 ← firm.sweep.add_large job s2 «from» i5 course.long key
    let v2 := index_mut_back s3
    ok { self with sums := v2 }
  else
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        firm.sweep.Sums) self.sums v.i
    let (a, _) := weight
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.x
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let (s4, s5) ← firm.sweep.add_numbers course.e job s2 «from» v.t a s3
    let v3 := index_mut_back s4
    let v4 := deref_mut_back1 s5
    let z1 := deref_mut_back v4
    ok { self with sums := v3, x := z1 }

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::read]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Work.read
  (self : firm.sweep.Work) (long1 : keys.Long) (job : firm.sweep.Job)
  (v : firm.sweep.Visit) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize) :
  Result firm.sweep.Work
  := do
  let i ← 2#usize * job.class
  let each ← i - 1#usize
  let len ← firm.sweep.Job.units job v.t
  let head ← 4#usize * v.first
  let i1 ← job.at / each
  let «from» ← i1 - head
  let i2 ← job.at + len
  let i3 ← core.num.Usize.div_ceil i2 each
  let «to» ← i3 - head
  let b ←
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqUsize
      core.cmp.PartialEqUsize core.cmp.PartialEqUsize self.last (job.at, len,
      job.class)
  if b
  then
    let z := self.bytes
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let s := alloc.vec.Vec.deref v1
    let s1 ← core.slice.SliceArray.as_flattened s
    let i4 ← 4#usize * «from»
    let i5 ← v.skip + i4
    let i6 ← 4#usize * «to»
    let i7 ← v.skip + i6
    let bytes ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) s1 { start := i5, «end» := i7 }
    let i8 ← job.at % each
    let i9 ← job.at - i8
    let r ←
      firm.sweep.Read.all self.residues bytes
        { first := i9, short := (job.class = 2#usize), long := long1 } cipher
        key
    ok { self with residues := r, last := (job.at, len, job.class) }
  else ok self

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::job]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Work.job
  (self : firm.sweep.Work) (course : firm.sweep.Course) (job : firm.sweep.Job)
  (v : firm.sweep.Visit) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize) :
  Result firm.sweep.Work
  := do
  if job.class = 0#usize
  then firm.sweep.Work.words self course job v
  else
    if job.class > 2#usize
    then firm.sweep.Work.broad self course job v key
    else
      let weight ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.U32 × Std.U32)) self.weights job.table
      let self1 ← firm.sweep.Work.read self course.long job v cipher key
      let (_, i, i1) := weight
      let i2 ← job.class - 1#usize
      let weight1 ← Array.index_usize (Array.make 2#usize [ i, i1 ]) i2
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          firm.sweep.Sums) self1.sums v.i
      let s1 ← firm.sweep.add_residues job s self1.residues v.t weight1
      let v1 := index_mut_back s1
      ok { self1 with sums := v1 }

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::range]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Work.range_loop.body
  (s : small.Small) (l : firm.sweep.Logs) (l1 : keys.Long) (i : Std.U32)
  (read : Bool) (v : alloc.vec.Vec firm.sweep.Broad)
  (v1 : alloc.vec.Vec (alloc.vec.Vec firm.sweep.Range))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 16#usize))) (i1 : Std.Usize)
  (i2 : Std.Usize) (jobs : Slice firm.sweep.Job) (set : Std.U32)
  (t : Std.Usize) (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (skip : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : firm.sweep.Work) (read1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Work ×
    Bool) firm.sweep.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k1 =>
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v3
        k1
    let j ← Slice.index_usize jobs i6
    let b ← program.Family.holds j.family set
    if b
    then
      let self1 ←
        firm.sweep.Work.pour self read1
          { first := i3, count := i4, jobs := v3, before := i5 } cipher key
      let j1 ← Slice.index_usize jobs i6
      let self2 ←
        firm.sweep.Work.job self1
          {
            e := s,
            logs := l,
            long := l1,
            meets := i,
            once := read,
            broad := v,
            layout := { by_t := v1, numbers := v2, room := i1, all := i2 }
          } j1 { i := i6, t, first := i3, skip } cipher key
      ok (cont (iter1, self2, true))
    else ok (cont (iter1, self, read1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::range]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Work.range_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.sweep.Work)
  (s : small.Small) (l : firm.sweep.Logs) (l1 : keys.Long) (i : Std.U32)
  (read : Bool) (v : alloc.vec.Vec firm.sweep.Broad)
  (v1 : alloc.vec.Vec (alloc.vec.Vec firm.sweep.Range))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 16#usize))) (i1 : Std.Usize)
  (i2 : Std.Usize) (jobs : Slice firm.sweep.Job) (set : Std.U32)
  (t : Std.Usize) (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (read1 : Bool) (skip : Std.Usize) :
  Result firm.sweep.Work
  := do
  loop
    (fun (iter1, self1, read2) => firm.sweep.Work.range_loop.body s l l1 i read
      v v1 v2 i1 i2 jobs set t cipher key i3 i4 v3 i5 skip iter1 self1 read2)
    (iter, self, read1)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::range]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Work.range
  (self : firm.sweep.Work) (course : firm.sweep.Course)
  (jobs : Slice firm.sweep.Job) (t : (Std.U32 × Std.Usize × Std.Usize))
  (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize) :
  Result firm.sweep.Work
  := do
  let (set, t1, r) := t
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      firm.sweep.Range)) course.layout.by_t t1
  let range ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      firm.sweep.Range) v r
  let skip ← firm.sweep.Range.skip range course.once
  let i := alloc.vec.Vec.len range.jobs
  firm.sweep.Work.range_loop { start := 0#usize, «end» := i } self course.e
    course.logs course.long course.meets course.once course.broad
    course.layout.by_t course.layout.numbers course.layout.room
    course.layout.all jobs set t1 cipher key range.first range.count 
    range.jobs range.before course.once skip

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::ranges]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.Work.ranges_loop.body
  (s : small.Small) (l : firm.sweep.Logs) (l1 : keys.Long) (i : Std.U32)
  (b : Bool) (v : alloc.vec.Vec firm.sweep.Broad)
  (v1 : alloc.vec.Vec (alloc.vec.Vec firm.sweep.Range))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 16#usize))) (i1 : Std.Usize)
  (i2 : Std.Usize) (jobs : Slice firm.sweep.Job) (set : Std.U32)
  (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : firm.sweep.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Work)
    firm.sweep.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some r =>
    let self1 ←
      firm.sweep.Work.range self
        {
          e := s,
          logs := l,
          long := l1,
          meets := i,
          once := b,
          broad := v,
          layout := { by_t := v1, numbers := v2, room := i1, all := i2 }
        } jobs (set, t, r) cipher key
    ok (cont (iter1, self1))

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::ranges]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.Work.ranges_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.sweep.Work)
  (s : small.Small) (l : firm.sweep.Logs) (l1 : keys.Long) (i : Std.U32)
  (b : Bool) (v : alloc.vec.Vec firm.sweep.Broad)
  (v1 : alloc.vec.Vec (alloc.vec.Vec firm.sweep.Range))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 16#usize))) (i1 : Std.Usize)
  (i2 : Std.Usize) (jobs : Slice firm.sweep.Job) (set : Std.U32)
  (cipher : Option ext.Cipher) (key : Array Std.U8 64#usize) (t : Std.Usize) :
  Result firm.sweep.Work
  := do
  loop
    (fun (iter1, self1) => firm.sweep.Work.ranges_loop.body s l l1 i b v v1 v2
      i1 i2 jobs set cipher key t iter1 self1)
    (iter, self)

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::ranges]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Work.ranges
  (self : firm.sweep.Work) (course : firm.sweep.Course)
  (jobs : Slice firm.sweep.Job) (set : Std.U32) (cipher : Option ext.Cipher)
  (key : Array Std.U8 64#usize) :
  Result firm.sweep.Work
  := do
  let i ← lift (set &&& course.meets)
  let i1 ← core.num.U32.count_ones i
  let t ← lift (UScalar.cast .Usize i1)
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.U8 16#usize))) course.layout.numbers t
  let s := alloc.vec.Vec.deref v
  let f ← firm.sweep.Fill.encrypt self.bytes course.once cipher s
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      firm.sweep.Range)) course.layout.by_t t
  let i2 := alloc.vec.Vec.len v1
  firm.sweep.Work.ranges_loop { start := 0#usize, «end» := i2 }
    { self with bytes := f } course.e course.logs course.long course.meets
    course.once course.broad course.layout.by_t course.layout.numbers
    course.layout.room course.layout.all jobs set cipher key t

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Work}::seed]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Work.seed
  (self : firm.sweep.Work) (course : firm.sweep.Course)
  (tables : Slice firm.sweep.Table) (jobs : Slice firm.sweep.Job)
  (p : (Std.Usize × Std.U32)) (key : Array Std.U8 64#usize) :
  Result firm.sweep.Work
  := do
  let (n, set) := p
  let cipher ← firm.sweep.cipher course.long key
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.weights)
  let s1 ← firm.sweep.weights tables set s
  let s2 := alloc.vec.Vec.deref course.broad
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.far)
  let s4 ← firm.sweep.far course.e s2 set s3
  let v := deref_mut_back s1
  let v1 := deref_mut_back1 s4
  let self1 ←
    firm.sweep.Work.ranges
      { self with weights := v, far := v1, last := (0#usize, 0#usize, 0#usize)
      } course jobs set cipher key
  let i ← n + 1#usize
  let a ← firm.sweep.SPANS
  let i1 ← Array.index_usize a 1#usize
  let i2 ← i % i1
  let self2 ←
    if i2 = 0#usize
    then
      do
      let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut self1.sums)
      let i3 ← n + 1#usize
      let a1 ← firm.sweep.SPANS
      let i4 ← Array.index_usize a1 0#usize
      let i5 ← i3 % i4
      let s6 ← firm.sweep.reduce jobs s5 (i5 = 0#usize)
      let v2 := deref_mut_back2 s6
      ok { self1 with sums := v2 }
    else
      do
      let i3 ← n + 1#usize
      let a1 ← firm.sweep.SPANS
      let i4 ← Array.index_usize a1 0#usize
      let i5 ← i3 % i4
      if i5 = 0#usize
      then
        let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut self1.sums)
        let i6 ← n + 1#usize
        let a2 ← firm.sweep.SPANS
        let i7 ← Array.index_usize a2 0#usize
        let i8 ← i6 % i7
        let s6 ← firm.sweep.reduce jobs s5 (i8 = 0#usize)
        let v2 := deref_mut_back2 s6
        ok { self1 with sums := v2 }
      else ok self1
  let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut self2.sums)
  let i3 ← n + 1#usize
  let i4 ← firm.sweep.SPAN
  let i5 ← i3 % i4
  if i5 = 0#usize
  then
    let i6 := Slice.len jobs
    let s6 ← firm.sweep.reduce_large s5 i6
    let v2 := deref_mut_back2 s6
    ok { self2 with sums := v2 }
  else
    let s6 ← firm.sweep.reduce_large s5 0#usize
    let v2 := deref_mut_back2 s6
    ok { self2 with sums := v2 }

/-- [seed_engine::firm::sweep::{seed_engine::firm::sweep::Derived}::turn]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Derived.turn
  (self : firm.sweep.Derived) (keys1 : keys.Keys)
  (name1 : Array Std.U8 64#usize) (used : Slice Std.Usize) (n : Std.Usize) :
  Result firm.sweep.Derived
  := do
  let b ← core.num.Usize.is_multiple_of n lanes.LANES
  if b
  then
    let i := Slice.len used
    let i1 ← n + lanes.LANES
    let «end» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.Usize) used { start := n, «end» }
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.kappa
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice (Array Std.U8 64#usize))) a
        ()
    let (s2, s3) ← firm.sweep.derive keys1 self.start name1 s self.states s1
    let a1 := index_mut_back s3
    let z := deref_mut_back a1
    ok { self with states := s2, kappa := z }
  else ok self

/-- [seed_engine::firm::sweep::pass]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.pass_loop.body
  (course : firm.sweep.Course) (tables : Slice firm.sweep.Table)
  (jobs : Slice firm.sweep.Job) (keys1 : keys.Keys)
  (name1 : Array Std.U8 64#usize) (used : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (work : firm.sweep.Work)
  (derived : firm.sweep.Derived) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.sweep.Work ×
    firm.sweep.Derived) (firm.sweep.Work × firm.sweep.Derived))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (work, derived))
  | some n =>
    let s := alloc.vec.Vec.deref used
    let derived1 ← firm.sweep.Derived.turn derived keys1 name1 s n
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        used n
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        keys1.sets i
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        derived1.kappa
    let i2 ← n % lanes.LANES
    let a1 ← Array.index_usize a i2
    let work1 ← firm.sweep.Work.seed work course tables jobs (n, i1) a1
    ok (cont (iter1, work1, derived1))

/-- [seed_engine::firm::sweep::pass]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.pass_loop
  (iter : core.ops.range.Range Std.Usize) (work : firm.sweep.Work)
  (derived : firm.sweep.Derived) (course : firm.sweep.Course)
  (tables : Slice firm.sweep.Table) (jobs : Slice firm.sweep.Job)
  (keys1 : keys.Keys) (name1 : Array Std.U8 64#usize)
  (used : alloc.vec.Vec Std.Usize) :
  Result (firm.sweep.Work × firm.sweep.Derived)
  := do
  loop
    (fun (iter1, work1, derived1) => firm.sweep.pass_loop.body course tables
      jobs keys1 name1 used iter1 work1 derived1)
    (iter, work, derived)

/-- [seed_engine::firm::sweep::pass]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.pass
  (work : firm.sweep.Work) (derived : firm.sweep.Derived)
  (course : firm.sweep.Course) (p : (keys.Keys × (Array Std.U8 64#usize)))
  (tables : Slice firm.sweep.Table) (jobs : Slice firm.sweep.Job) :
  Result (firm.sweep.Work × firm.sweep.Derived)
  := do
  let (keys1, name1) := p
  let used ← firm.sweep.used keys1 jobs
  let i := alloc.vec.Vec.len used
  firm.sweep.pass_loop { start := 0#usize, «end» := i } work derived course
    tables jobs keys1 name1 used

/-- [seed_engine::firm::sweep::drawn]: loop body 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sweep.drawn_loop.body
  (e : small.Small) (logs : firm.sweep.Logs) (jobs : Slice firm.sweep.Job)
  (sums : Slice firm.sweep.Sums) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.sweep.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Drawn)) (alloc.vec.Vec firm.sweep.Drawn))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let j ← Slice.index_usize jobs i
    let s ← Slice.index_usize sums i
    let d ← firm.sweep.Drawn.new e logs j s
    let out1 ← alloc.vec.Vec.push out d
    ok (cont (iter1, out1))

/-- [seed_engine::firm::sweep::drawn]: loop 0:
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sweep.drawn_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (logs : firm.sweep.Logs) (jobs : Slice firm.sweep.Job)
  (sums : Slice firm.sweep.Sums) (out : alloc.vec.Vec firm.sweep.Drawn) :
  Result (alloc.vec.Vec firm.sweep.Drawn)
  := do
  loop
    (fun (iter1, out1) => firm.sweep.drawn_loop.body e logs jobs sums iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::sweep::drawn]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.drawn
  (e : small.Small) (logs : firm.sweep.Logs) (jobs : Slice firm.sweep.Job)
  (sums : Slice firm.sweep.Sums) :
  Result (alloc.vec.Vec firm.sweep.Drawn)
  := do
  let i := Slice.len jobs
  let out := alloc.vec.Vec.with_capacity firm.sweep.Drawn i
  let i1 := Slice.len jobs
  firm.sweep.drawn_loop { start := 0#usize, «end» := i1 } e logs jobs sums out

/-- [seed_engine::firm::sweep::sweep]:
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.sweep
  (keys1 : keys.Keys)
  (p : ((Array Std.U64 25#usize) × (Array Std.U8 64#usize))) (meets : Std.U32)
  (tables : Slice firm.sweep.Table) (jobs : Slice firm.sweep.Job) :
  Result (alloc.vec.Vec firm.sweep.Drawn)
  := do
  let («prefix», name1) := p
  let e ← keys.Terms.small keys1.terms
  let s ← keys.Terms.small keys1.terms
  let logs ← firm.sweep.Logs.new s
  let (sums, most) ← firm.sweep.empty e logs jobs
  let i ← if most > 0#usize
          then ok (Slice.len tables)
          else ok 0#usize
  let broad ← firm.sweep.broads e tables i
  let i1 ← if meets = 0#u32
           then ok 1#usize
           else keys1.terms.f + 1#usize
  let layout ← firm.sweep.Layout.new jobs i1
  let r ← long.Reader.new keys1.terms.long
  let a := Array.repeat 16#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 16#usize core.clone.CloneU8) a
      layout.all
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let i2 ← 4#usize * layout.room
  let i3 ← 2#usize * firm.sweep.RUN
  let i4 ← i2 + i3
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i4
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 most
  let z2 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
  let i5 := Slice.len tables
  let v3 ←
    alloc.vec.from_elem (BuiltinClone (Std.Usize × Std.U32 × Std.U32))
      (0#usize, 0#u32, 0#u32) i5
  let i6 := alloc.vec.Vec.len broad
  let v4 ←
    alloc.vec.from_elem (BuiltinClone ((Array Std.U64 8#usize) × Std.U64))
      (gr.ONE, 1#u64) i6
  let s1 ← lanes.States.new
  let a1 := Array.repeat 64#usize 0#u8
  let a2 := Array.repeat 4#usize a1
  let z3 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) a2
  let b ← firm.sweep.at_once keys1.terms.long meets jobs
  let (work, _) ←
    firm.sweep.pass
      {
        sums,
        reader := r,
        bytes := z,
        residues := { x := z1, count := 0#usize },
        x := z2,
        weights := v3,
        far := v4,
        last := (0#usize, 0#usize, 0#usize)
      } { start := «prefix», states := s1, kappa := z3 }
      { e, logs, long := keys1.terms.long, meets, once := b, broad, layout }
      (keys1, name1) tables jobs
  let s2 := alloc.vec.Vec.deref work.sums
  firm.sweep.drawn e logs jobs s2

end seed_engine
