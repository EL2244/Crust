-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
import Rust.SeedEngineFirm.Funs.FirmSweep
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.Sort
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::crew::STACK]
    Source: 'seed-engine/src/firm/crew.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.crew.STACK : Result Std.Usize := 1#usize <<< 15#i32

/-- [seed_engine::firm::crew::{impl core::clone::Clone for seed_engine::firm::crew::Crew}::clone]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Crew.Insts.CoreCloneClone.clone
  (self : firm.crew.Crew) : Result firm.crew.Crew := do
  let i ← lift (core.clone.impls.CloneU32.clone self.preparers)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.kid
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.setup
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.me)
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) self.pairs
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.sets
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) self.covers
  ok
    {
      preparers := i,
      kid := a,
      setup := a1,
      me := i1,
      pairs := v,
      sets := v1,
      covers := v2
    }

/-- Trait implementation: [seed_engine::firm::crew::{impl core::clone::Clone for seed_engine::firm::crew::Crew}]
    Source: 'seed-engine/src/firm/crew.rs' -/
@[reducible]
def _root_.seed_engine.firm.crew.Crew.Insts.CoreCloneClone : core.clone.Clone firm.crew.Crew := {
  clone := firm.crew.Crew.Insts.CoreCloneClone.clone
}

/-- [seed_engine::firm::crew::{impl core::ops::drop::Drop for seed_engine::firm::crew::Crew}::drop]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Crew.Insts.CoreOpsDropDrop.drop
  (self : firm.crew.Crew) : Result firm.crew.Crew := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.covers
  ok { self with pairs := v, covers := v1 }

/-- Trait implementation: [seed_engine::firm::crew::{impl core::ops::drop::Drop for seed_engine::firm::crew::Crew}]
    Source: 'seed-engine/src/firm/crew.rs' -/
@[reducible]
def _root_.seed_engine.firm.crew.Crew.Insts.CoreOpsDropDrop : core.ops.drop.Drop firm.crew.Crew
  := {
  drop := firm.crew.Crew.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::new]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Pieces.new
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize) :
  Result firm.crew.Pieces
  := do
  let block := Array.repeat 136#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
      { «end» := 64#usize }
  let s1 ← lift (Array.to_slice keys1.name)
  let s2 ← lift (Array.to_slice kid)
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  let a ← hash.digest (Rust.toStr "seed-engine/firm-key-name") s3
  let s4 ← lift (Array.to_slice a)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s4
  let block1 := index_mut_back s5
  let (s6, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block1
      { start := 72#usize, «end» := 75#usize }
  let s7 ← lift (Array.to_slice (Array.make 3#usize [ 0#u8, 1#u8, 4#u8 ]))
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let block2 := index_mut_back1 s8
  let block3 ← Array.update block2 135#usize 128#u8
  let start ← lanes.prefix (Rust.toStr "KMAC") (Rust.toStr "seed-engine/firm-key")
  let s9 ← lanes.States.new
  let s10 ← lanes.States.new
  ok { start, keyed := s9, states := s10, block := block3 }

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::key]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Pieces.key_loop0.body
  (keys1 : keys.Keys) (these : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (key : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize)) (lanes.States × keys.Keys × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, keys1, key))
  | some l =>
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) key
        { start := 5#usize, «end» := 37#usize }
    let i ← Slice.index_usize these l
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) keys1.seeds i
    let s2 ← lift (Array.to_slice a)
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let key1 := index_mut_back s3
    let s4 ← lanes.States.absorb s l key1
    ok (cont (iter1, s4, key1))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::key]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Pieces.key_loop0
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (keys1 : keys.Keys) (these : Slice Std.Usize) (key : Array Std.U8 136#usize)
  :
  Result (lanes.States × keys.Keys × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, s1, key1) => firm.crew.Pieces.key_loop0.body keys1 these iter1
      s1 key1)
    (iter, s, key)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::key]: loop body 1:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Pieces.key_loop1.body
  (keys1 : keys.Keys) (these : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (a : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize)) (lanes.States × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, a))
  | some l =>
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := 64#usize, «end» := 68#usize }
    let i ← Slice.index_usize these l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        keys1.sets i
    let a1 ← lift (core.num.U32.to_le_bytes i1)
    let s2 ← lift (Array.to_slice a1)
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let a2 := index_mut_back s3
    let s4 ← lanes.States.absorb s l a2
    ok (cont (iter1, s4, a2))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::key]: loop 1:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Pieces.key_loop1
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (a : Array Std.U8 136#usize) (keys1 : keys.Keys) (these : Slice Std.Usize) :
  Result (lanes.States × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, s1, a1) => firm.crew.Pieces.key_loop1.body keys1 these iter1
      s1 a1)
    (iter, s, a)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::key]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Pieces.key
  (self : firm.crew.Pieces) (keys1 : keys.Keys) (these : Slice Std.Usize) :
  Result firm.crew.Pieces
  := do
  let key := Array.repeat 136#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) key
      { «end» := 5#usize }
  let s1 ← lift (Array.to_slice lanes.KEY_HEAD)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let s3 ← lanes.States.start self.keyed self.start
  let i := Slice.len these
  let key1 := index_mut_back s2
  let (s4, keys2, key2) ←
    firm.crew.Pieces.key_loop0 { start := 0#usize, «end» := i } s3 keys1 these
      key1
  let s5 ← lanes.States.permute s4
  let i1 := Slice.len these
  let (s6, a) ←
    firm.crew.Pieces.key_loop1 { start := 0#usize, «end» := i1 } s5 self.block
      keys2 these
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) key2
  ok { self with keyed := s6, block := a }

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::make]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Pieces.make_loop0.body
  («from» : Option Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : firm.crew.Pieces) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.crew.Pieces)
    firm.crew.Pieces)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some w =>
    let a ←
      match «from» with
      | none => Array.index_usize self.keyed.words w
      | some l =>
        do
        let a1 ← Array.index_usize self.keyed.words w
        let i ← Array.index_usize a1 l
        ok (Array.repeat 4#usize i)
    let a1 ← Array.update self.states.words w a
    ok (cont (iter1, { self with states := { self.states with words := a1 } }))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::make]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Pieces.make_loop0
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces)
  («from» : Option Std.Usize) :
  Result firm.crew.Pieces
  := do
  loop
    (fun (iter1, self1) => firm.crew.Pieces.make_loop0.body «from» iter1 self1)
    (iter, self)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::make]: loop body 1:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Pieces.make_loop1.body
  (sets : Slice Std.U32) (which : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.crew.Pieces)
    firm.crew.Pieces)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let i ← Slice.index_usize which l
    let i1 ← Slice.index_usize sets i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< 32#i32
    let a ← Array.index_usize self.states.words 8#usize
    let i4 ← Array.index_usize a l
    let i5 ← lift (i4 ^^^ i3)
    let (a1, index_mut_back) ← Array.index_mut_usize self.states.words 8#usize
    let a2 ← Array.update a1 l i5
    let a3 := index_mut_back a2
    ok (cont (iter1, { self with states := { self.states with words := a3 } }))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::make]: loop 1:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Pieces.make_loop1
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces)
  (sets : Slice Std.U32) (which : Slice Std.Usize) :
  Result firm.crew.Pieces
  := do
  loop
    (fun (iter1, self1) => firm.crew.Pieces.make_loop1.body sets which iter1
      self1)
    (iter, self)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::make]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Pieces.make
  (self : firm.crew.Pieces) («from» : Option Std.Usize) (sets : Slice Std.U32)
  (which : Slice Std.Usize) :
  Result firm.crew.Pieces
  := do
  let self1 ←
    firm.crew.Pieces.make_loop0 { start := 0#usize, «end» := 25#usize } self
      «from»
  let i := Slice.len which
  let self2 ←
    firm.crew.Pieces.make_loop1 { start := 0#usize, «end» := i } self1 sets
      which
  let s ← lanes.States.permute self2.states
  ok { self2 with states := s }

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::add]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Pieces.add_loop.body
  (self : firm.crew.Pieces) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («to» : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some w =>
    let a ← Array.index_usize self.states.words w
    let i ← Array.index_usize a l
    let i1 ← Array.index_usize «to» w
    let i2 ← lift (i1 ^^^ i)
    let a1 ← Array.update «to» w i2
    ok (cont (iter1, a1))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::add]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Pieces.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces)
  (l : Std.Usize) («to» : k.K) :
  Result k.K
  := do
  loop
    (fun (iter1, to1) => firm.crew.Pieces.add_loop.body self l iter1 to1)
    (iter, «to»)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::add]:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[reducible]
def _root_.seed_engine.firm.crew.Pieces.add
  (self : firm.crew.Pieces) (l : Std.Usize) («to» : k.K) : Result k.K := do
  firm.crew.Pieces.add_loop { start := 0#usize, «end» := 4#usize } self l «to»

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::add_all]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Pieces.add_all_loop.body
  (self : firm.crew.Pieces) (which : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K)) (Slice
    k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize which i
    let (k1, index_mut_back) ← Slice.index_mut_usize sum i1
    let k2 ← firm.crew.Pieces.add self i k1
    let s := index_mut_back k2
    ok (cont (iter1, s))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::add_all]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Pieces.add_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces)
  (which : Slice Std.Usize) (sum : Slice k.K) :
  Result (Slice k.K)
  := do
  loop
    (fun (iter1, sum1) => firm.crew.Pieces.add_all_loop.body self which iter1
      sum1)
    (iter, sum)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::add_all]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Pieces.add_all
  (self : firm.crew.Pieces) (which : Slice Std.Usize) (sum : Slice k.K) :
  Result (Slice k.K)
  := do
  let i := Slice.len which
  firm.crew.Pieces.add_all_loop { start := 0#usize, «end» := i } self which sum

/-- [seed_engine::firm::crew::group]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.group
  (all : Slice Std.Usize) (k1 : Std.Usize) : Result (Slice Std.Usize) := do
  let i ← lanes.LANES * k1
  let i1 := Slice.len all
  let i2 ← k1 + 1#usize
  let i3 ← lanes.LANES * i2
  let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i3
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.Usize) all { start := i, «end» := i4 }

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::spread]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Pieces.spread_loop.body
  (l : Std.Usize) (sets : Slice Std.U32) (into : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces)
  (sum : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.crew.Pieces ×
    (Slice k.K)) (firm.crew.Pieces × (Slice k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some k1 =>
    let which ← firm.crew.group into k1
    let self1 ← firm.crew.Pieces.make self (some l) sets which
    let sum1 ← firm.crew.Pieces.add_all self1 which sum
    ok (cont (iter1, self1, sum1))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::spread]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Pieces.spread_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces)
  (l : Std.Usize) (sets : Slice Std.U32) (into : Slice Std.Usize)
  (sum : Slice k.K) :
  Result (firm.crew.Pieces × (Slice k.K))
  := do
  loop
    (fun (iter1, self1, sum1) => firm.crew.Pieces.spread_loop.body l sets into
      iter1 self1 sum1)
    (iter, self, sum)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::spread]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Pieces.spread
  (self : firm.crew.Pieces) (l : Std.Usize) (sets : Slice Std.U32)
  (into : Slice Std.Usize) (sum : Slice k.K) :
  Result (firm.crew.Pieces × (Slice k.K))
  := do
  let i := Slice.len into
  let i1 ← core.num.Usize.div_ceil i lanes.LANES
  firm.crew.Pieces.spread_loop { start := 0#usize, «end» := i1 } self l sets
    into sum

/-- [seed_engine::firm::crew::mark]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.mark_loop.body
  (set : Std.U32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (holds : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64))) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some u =>
    let i1 ← lift (UScalar.cast .U64 set)
    let i2 ← i1 >>> u
    let i3 ← lift (i2 &&& 1#u64)
    let i4 ← i % 64#usize
    let i5 ← i3 <<< i4
    let (v, index_mut_back) ← Slice.index_mut_usize holds u
    let i6 ← i / 64#usize
    let (i7, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i6
    let i8 ← lift (i7 ||| i5)
    let v1 := index_mut_back1 i8
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [seed_engine::firm::crew::mark]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.mark_loop
  (iter : core.ops.range.Range Std.Usize)
  (holds : Slice (alloc.vec.Vec Std.U64)) (set : Std.U32) (i : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, holds1) => firm.crew.mark_loop.body set i iter1 holds1)
    (iter, holds)

/-- [seed_engine::firm::crew::mark]:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[reducible]
def _root_.seed_engine.firm.crew.mark
  (holds : Slice (alloc.vec.Vec Std.U64)) (n : Std.Usize) (set : Std.U32)
  (i : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  firm.crew.mark_loop { start := 0#usize, «end» := n } holds set i

/-- [seed_engine::firm::crew::rows]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.rows_loop.body
  (n : Std.Usize) (sets : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (holds : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut holds)
    let i1 ← Slice.index_usize sets i
    let s1 ← firm.crew.mark s n i1 i
    let holds1 := deref_mut_back s1
    ok (cont (iter1, holds1))

/-- [seed_engine::firm::crew::rows]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.rows_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (sets : Slice Std.U32) (holds : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, holds1) => firm.crew.rows_loop.body n sets iter1 holds1)
    (iter, holds)

/-- [seed_engine::firm::crew::rows]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.rows
  (n : Std.Usize) (sets : Slice Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len sets
  let i1 ← core.num.Usize.div_ceil i 64#usize
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let holds ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v n
  let i2 := Slice.len sets
  firm.crew.rows_loop { start := 0#usize, «end» := i2 } n sets holds

/-- [seed_engine::firm::crew::places]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.places_loop.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some «at» => let all1 ← alloc.vec.Vec.push all «at»
                 ok (cont (iter1, all1))

/-- [seed_engine::firm::crew::places]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.places_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => firm.crew.places_loop.body iter1 all1)
    (iter, all)

/-- [seed_engine::firm::crew::places]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.places
  (count : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let all := alloc.vec.Vec.with_capacity Std.Usize count
  firm.crew.places_loop { start := 0#usize, «end» := count } all

/-- [seed_engine::firm::crew::join]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.join_loop.body
  (row : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (met : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done met)
  | some w =>
    let i ← Slice.index_usize row w
    let i1 ← Slice.index_usize met w
    let i2 ← lift (i1 ||| i)
    let s ← Slice.update met w i2
    ok (cont (iter1, s))

/-- [seed_engine::firm::crew::join]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.join_loop
  (iter : core.ops.range.Range Std.Usize) (met : Slice Std.U64)
  (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, met1) => firm.crew.join_loop.body row iter1 met1)
    (iter, met)

/-- [seed_engine::firm::crew::join]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.join
  (met : Slice Std.U64) (row : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len met
  firm.crew.join_loop { start := 0#usize, «end» := i } met row

/-- [seed_engine::firm::crew::meet]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.meet_loop.body
  (holds : Slice (alloc.vec.Vec Std.U64)) (left : Std.U32)
  (met : Slice Std.U64) :
  Result (ControlFlow (Std.U32 × (Slice Std.U64)) (Slice Std.U64))
  := do
  if left != 0#u32
  then
    let i ← core.num.U32.trailing_zeros left
    let i1 ← lift (UScalar.cast .Usize i)
    let v ← Slice.index_usize holds i1
    let s := alloc.vec.Vec.deref v
    let met1 ← firm.crew.join met s
    let i2 ← left - 1#u32
    let left1 ← lift (left &&& i2)
    ok (cont (left1, met1))
  else ok (done met)

/-- [seed_engine::firm::crew::meet]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.meet_loop
  (holds : Slice (alloc.vec.Vec Std.U64)) (left : Std.U32)
  (met : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (left1, met1) => firm.crew.meet_loop.body holds left1 met1)
    (left, met)

/-- [seed_engine::firm::crew::meet]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.meet
  (holds : Slice (alloc.vec.Vec Std.U64)) (left : Std.U32)
  (met : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let met1 ← core.slice.Slice.fill core.clone.CloneU64 met 0#u64
  firm.crew.meet_loop holds left met1

/-- [seed_engine::firm::crew::open]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.open
  (free : Std.U64) (w : Std.Usize) (count : Std.Usize) : Result Bool := do
  if free != 0#u64
  then
    let i ← 64#usize * w
    let i1 ← core.num.U64.trailing_zeros free
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← i + i2
    ok (i3 < count)
  else ok false

/-- [seed_engine::firm::crew::free_in]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.free_in_loop.body
  (w : Std.Usize) (count : Std.Usize) (free : Std.U64)
  (into : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow (Std.U64 × (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec
    Std.Usize))
  := do
  let b ← firm.crew.open free w count
  if b
  then
    let i ← 64#usize * w
    let i1 ← core.num.U64.trailing_zeros free
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← i + i2
    let into1 ← alloc.vec.Vec.push into i3
    let i4 ← free - 1#u64
    let free1 ← lift (free &&& i4)
    ok (cont (free1, into1))
  else ok (done into)

/-- [seed_engine::firm::crew::free_in]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.free_in_loop
  (free : Std.U64) (w : Std.Usize) (count : Std.Usize)
  (into : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (free1, into1) => firm.crew.free_in_loop.body w count free1 into1)
    (free, into)

/-- [seed_engine::firm::crew::free_in]:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[reducible]
def _root_.seed_engine.firm.crew.free_in
  (free : Std.U64) (w : Std.Usize) (count : Std.Usize)
  (into : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  firm.crew.free_in_loop free w count into

/-- [seed_engine::firm::crew::free]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.free_loop.body
  (met : Slice Std.U64) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (into : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some w =>
    let i ← Slice.index_usize met w
    let i1 ← lift (~~~ i)
    let into1 ← firm.crew.free_in i1 w count into
    ok (cont (iter1, into1))

/-- [seed_engine::firm::crew::free]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.free_loop
  (iter : core.ops.range.Range Std.Usize) (met : Slice Std.U64)
  (count : Std.Usize) (into : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, into1) => firm.crew.free_loop.body met count iter1 into1)
    (iter, into)

/-- [seed_engine::firm::crew::free]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.free
  (met : Slice Std.U64) (count : Std.Usize) (into : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len met
  firm.crew.free_loop { start := 0#usize, «end» := i } met count into

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Wanted}::add]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Wanted.add_loop.body
  (keys1 : keys.Keys) (these : Slice Std.Usize) (sets : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Wanted)
  (pieces1 : firm.crew.Pieces) (sum : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.crew.Wanted ×
    firm.crew.Pieces × (Slice k.K)) (firm.crew.Wanted × firm.crew.Pieces ×
    (Slice k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, pieces1, sum))
  | some l =>
    let s := alloc.vec.Vec.deref self.holds
    let i ← Slice.index_usize these l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        keys1.sets i
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.met)
    let s2 ← firm.crew.meet s i1 s1
    let v := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref v
    let i2 := Slice.len sets
    let v1 ← firm.crew.free s3 i2 self.into
    let s4 := alloc.vec.Vec.deref v1
    let (pieces2, sum1) ← firm.crew.Pieces.spread pieces1 l sets s4 sum
    let v2 ← alloc.vec.Vec.clear Global v1
    ok (cont (iter1, { self with met := v, into := v2 }, pieces2, sum1))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Wanted}::add]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Wanted.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Wanted)
  (keys1 : keys.Keys) (pieces1 : firm.crew.Pieces) (these : Slice Std.Usize)
  (sets : Slice Std.U32) (sum : Slice k.K) :
  Result (firm.crew.Wanted × firm.crew.Pieces × (Slice k.K))
  := do
  loop
    (fun (iter1, self1, pieces2, sum1) => firm.crew.Wanted.add_loop.body keys1
      these sets iter1 self1 pieces2 sum1)
    (iter, self, pieces1, sum)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Wanted}::add]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Wanted.add
  (self : firm.crew.Wanted) (keys1 : keys.Keys) (pieces1 : firm.crew.Pieces)
  (these : Slice Std.Usize) (sets : Slice Std.U32) (sum : Slice k.K) :
  Result (firm.crew.Wanted × firm.crew.Pieces × (Slice k.K))
  := do
  let i := Slice.len these
  firm.crew.Wanted.add_loop { start := 0#usize, «end» := i } self keys1 pieces1
    these sets sum

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Wanted}::add_all]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Wanted.add_all_loop.body
  (t : keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (sets : Slice Std.U32) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Wanted)
  (pieces1 : firm.crew.Pieces) (sum : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.crew.Wanted ×
    firm.crew.Pieces × (Slice k.K)) (firm.crew.Wanted × firm.crew.Pieces ×
    (Slice k.K)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (self, pieces1, sum))
  | some first =>
    let s := alloc.vec.Vec.deref all
    let these ← firm.crew.group s first
    let pieces2 ←
      firm.crew.Pieces.key pieces1
        {
          terms := t,
          me := i,
          «name» := a,
          pairs := v,
          sets := v1,
          seeds := v2,
          crews := v3,
          covers := v4,
          tag := t1,
          origin := o,
          salt := a1,
          «seal» := o1
        } these
    let (self1, pieces3, sum1) ←
      firm.crew.Wanted.add self
        {
          terms := t,
          me := i,
          «name» := a,
          pairs := v,
          sets := v1,
          seeds := v2,
          crews := v3,
          covers := v4,
          tag := t1,
          origin := o,
          salt := a1,
          «seal» := o1
        } pieces2 these sets sum
    ok (cont (iter1, self1, pieces3, sum1))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Wanted}::add_all]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Wanted.add_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Wanted)
  (t : keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (pieces1 : firm.crew.Pieces) (sets : Slice Std.U32) (sum : Slice k.K)
  (all : alloc.vec.Vec Std.Usize) :
  Result (firm.crew.Wanted × firm.crew.Pieces × (Slice k.K))
  := do
  loop
    (fun (iter1, self1, pieces2, sum1) => firm.crew.Wanted.add_all_loop.body t
      i a v v1 v2 v3 v4 t1 o a1 o1 sets all iter1 self1 pieces2 sum1)
    (iter, self, pieces1, sum)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Wanted}::add_all]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Wanted.add_all
  (self : firm.crew.Wanted) (keys1 : keys.Keys) (pieces1 : firm.crew.Pieces)
  (sets : Slice Std.U32) (sum : Slice k.K) :
  Result (firm.crew.Wanted × firm.crew.Pieces × (Slice k.K))
  := do
  let i := alloc.vec.Vec.len keys1.sets
  let all ← firm.crew.places i
  let i1 := alloc.vec.Vec.len all
  let i2 ← core.num.Usize.div_ceil i1 lanes.LANES
  firm.crew.Wanted.add_all_loop { start := 0#usize, «end» := i2 } self
    keys1.terms keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds
    keys1.crews keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal
    pieces1 sets sum all

/-- [seed_engine::firm::crew::key]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.key_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : k.K)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i, «end» := i2 }
    let i3 ← Array.index_usize x w
    let a ← lift (core.num.U64.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, x, out1))

/-- [seed_engine::firm::crew::key]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.key_loop
  (iter : core.ops.range.Range Std.Usize) (x : k.K)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, x1, out1) => firm.crew.key_loop.body iter1 x1 out1)
    (iter, x, out)

/-- [seed_engine::firm::crew::key]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.key (x : k.K) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  firm.crew.key_loop { start := 0#usize, «end» := 4#usize } x out

/-- [seed_engine::firm::crew::encoded]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.encoded_loop.body
  (sum : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k1 ← Slice.index_usize sum i
    let a ← firm.crew.key k1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) out i
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [seed_engine::firm::crew::encoded]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.encoded_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice k.K)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, out1) => firm.crew.encoded_loop.body sum iter1 out1)
    (iter, out)

/-- [seed_engine::firm::crew::encoded]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.encoded
  (sum : Slice k.K) : Result (alloc.vec.Vec (Array Std.U8 32#usize)) := do
  let a := Array.repeat 32#usize 0#u8
  let i := Slice.len sum
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a i
  let i1 := Slice.len sum
  firm.crew.encoded_loop { start := 0#usize, «end» := i1 } sum out

/-- [seed_engine::firm::crew::sums]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.sums
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize) (sets : Slice Std.U32) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  let holds ← firm.crew.rows keys1.terms.n sets
  let i := Slice.len sets
  let i1 ← core.num.Usize.div_ceil i 64#usize
  let met ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let pieces1 ← firm.crew.Pieces.new keys1 kid
  let i2 := Slice.len sets
  let v ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i2
  let sum ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes)) sum
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, _, s1) ←
    firm.crew.Wanted.add_all
      { holds, met, into := (alloc.vec.Vec.new Std.Usize) } keys1 pieces1 sets
      s
  let v2 := deref_mut_back1 s1
  let sum1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes)) sum1
  let s2 := alloc.vec.Vec.deref v3
  firm.crew.encoded s2

/-- [seed_engine::firm::crew::admits]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.admits (terms1 : keys.Terms) (set : Std.U32) : Result Bool := do
  let b ← keys.Terms.valid terms1
  if b
  then
    let i ← 3#usize * terms1.f
    let i1 ← i + 1#usize
    if terms1.n = i1
    then
      let i2 ← terms1.f + 1#usize
      if terms1.slots = i2
      then
        let i3 ← set >>> terms1.n
        if i3 = 0#u32
        then
          let i4 ← core.num.U32.count_ones set
          let i5 ← lift (UScalar.cast .Usize i4)
          let i6 ← 2#usize * terms1.f
          ok (i5 > i6)
        else ok false
      else ok false
    else ok false
  else ok false

/-- [seed_engine::firm::crew::with]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.with_loop.body
  (all : Slice Std.U32) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize all i
    let i2 ← i1 >>> me
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let i4 ← Slice.index_usize all i
      let out1 ← alloc.vec.Vec.push out i4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::crew::with]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.with_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U32)
  (me : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.crew.with_loop.body all me iter1 out1)
    (iter, out)

/-- [seed_engine::firm::crew::with]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.with
  (all : Slice Std.U32) (me : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len all
  firm.crew.with_loop { start := 0#usize, «end» := i } all me
    (alloc.vec.Vec.new Std.U32)

/-- [seed_engine::firm::crew::paired]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.paired_loop.body
  (me : Std.Usize) (others : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (asked : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done asked)
  | some i =>
    let i1 ← 1#u32 <<< me
    let i2 ← Slice.index_usize others i
    let i3 ← 1#u32 <<< i2
    let i4 ← lift (i1 ||| i3)
    let asked1 ← alloc.vec.Vec.push asked i4
    ok (cont (iter1, asked1))

/-- [seed_engine::firm::crew::paired]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.paired_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (others : Slice Std.Usize) (asked : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, asked1) => firm.crew.paired_loop.body me others iter1 asked1)
    (iter, asked)

/-- [seed_engine::firm::crew::paired]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.paired
  (me : Std.Usize) (others : Slice Std.Usize) (asked : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len others
  firm.crew.paired_loop { start := 0#usize, «end» := i } me others asked

/-- [seed_engine::firm::crew::moved]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.moved_loop.body
  (first : Std.Usize) (others : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («from» : Slice (Array Std.U8 32#usize))
  («to» : Slice (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    32#usize)) × (Slice (Array Std.U8 32#usize))) ((Slice (Array Std.U8
    32#usize)) × (Slice (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («from», «to»))
  | some i =>
    let i1 ← first + i
    let a ← Slice.index_usize «from» i1
    let i2 ← Slice.index_usize others i
    let s ← Slice.update «to» i2 a
    let i3 ← first + i
    let (a1, index_mut_back) ← Slice.index_mut_usize «from» i3
    let a2 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a1
    let s1 := index_mut_back a2
    ok (cont (iter1, s1, s))

/-- [seed_engine::firm::crew::moved]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.moved_loop
  (iter : core.ops.range.Range Std.Usize)
  («from» : Slice (Array Std.U8 32#usize)) (first : Std.Usize)
  (others : Slice Std.Usize) («to» : Slice (Array Std.U8 32#usize)) :
  Result ((Slice (Array Std.U8 32#usize)) × (Slice (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, from1, to1) => firm.crew.moved_loop.body first others iter1
      from1 to1)
    (iter, «from», «to»)

/-- [seed_engine::firm::crew::moved]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.moved
  («from» : Slice (Array Std.U8 32#usize)) (first : Std.Usize)
  (others : Slice Std.Usize) («to» : Slice (Array Std.U8 32#usize)) :
  Result ((Slice (Array Std.U8 32#usize)) × (Slice (Array Std.U8 32#usize)))
  := do
  let i := Slice.len others
  firm.crew.moved_loop { start := 0#usize, «end» := i } «from» first others
    «to»

/-- [seed_engine::firm::crew::ranked]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.ranked_loop.body
  (all : Slice Std.Usize) (ranks : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some k1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        ranks k1
    let i1 ← Slice.index_usize all i
    let i2 ← 1#u32 <<< i1
    let set1 ← lift (set ||| i2)
    ok (cont (iter1, set1))

/-- [seed_engine::firm::crew::ranked]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.ranked_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (ranks : alloc.vec.Vec Std.Usize) (set : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, set1) => firm.crew.ranked_loop.body all ranks iter1 set1)
    (iter, set)

/-- [seed_engine::firm::crew::ranked]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.ranked
  (all : Slice Std.Usize) (ranks : Std.U32) : Result Std.U32 := do
  let ranks1 ← program.members ranks
  let i := alloc.vec.Vec.len ranks1
  firm.crew.ranked_loop { start := 0#usize, «end» := i } all ranks1 0#u32

/-- [seed_engine::firm::crew::covers]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.covers_loop.body
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref all
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← firm.crew.ranked s i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::crew::covers]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.covers_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.crew.covers_loop.body all iter1 out1)
    (iter, out)

/-- [seed_engine::firm::crew::covers]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.covers
  (terms1 : keys.Terms) (preparers : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let all ← program.members preparers
  let b ← firm.crew.admits terms1 preparers
  if b
  then
    let i := alloc.vec.Vec.len all
    let i1 := alloc.vec.Vec.len all
    let i2 ← 2#usize * terms1.f
    let i3 ← i1 - i2
    let out ← keys.Terms.covers { terms1 with n := i, slots := i3 }
    let i4 := alloc.vec.Vec.len out
    firm.crew.covers_loop { start := 0#usize, «end» := i4 } all out
  else ok (alloc.vec.Vec.new Std.U32)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Crew}::new]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Crew.new
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize) (preparers : Std.U32) :
  Result (core.result.Result firm.crew.Crew Abort)
  := do
  let b ← firm.crew.admits keys1.terms preparers
  if b
  then
    let i ← preparers >>> keys1.me
    let i1 ← lift (i &&& 1#u32)
    if i1 = 0#u32
    then ok (core.result.Result.Err Abort.Order)
    else
      let b1 ← alloc.vec.Vec.is_empty Global keys1.tag.digest
      if b1
      then
        let i2 ← 1#u32 <<< keys1.me
        let i3 ← lift (~~~ i2)
        let i4 ← lift (preparers &&& i3)
        let others ← program.members i4
        let all ← firm.crew.covers keys1.terms preparers
        let s := alloc.vec.Vec.deref all
        let sets ← firm.crew.with s keys1.me
        let s1 := alloc.vec.Vec.deref sets
        let asked ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU32
            (alloc.vec.Vec.new Std.U32) s1
        let s2 := alloc.vec.Vec.deref others
        let asked1 ← firm.crew.paired keys1.me s2 asked
        let s3 := alloc.vec.Vec.deref asked1
        let covers ← firm.crew.sums keys1 kid s3
        let a := Array.repeat 32#usize 0#u8
        let pairs ←
          alloc.vec.from_elem (core.clone.CloneArray 32#usize
            core.clone.CloneU8) a keys1.terms.n
        let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut covers)
        let i5 := alloc.vec.Vec.len sets
        let s5 := alloc.vec.Vec.deref others
        let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut pairs)
        let (s7, s8) ← firm.crew.moved s4 i5 s5 s6
        let covers1 := deref_mut_back s7
        let i6 := alloc.vec.Vec.len sets
        let covers2 ← alloc.vec.Vec.truncate Global covers1 i6
        let pairs1 := deref_mut_back1 s8
        ok (core.result.Result.Ok
          {
            preparers,
            kid,
            setup := keys1.name,
            me := keys1.me,
            pairs := pairs1,
            sets,
            covers := covers2
          })
      else ok (core.result.Result.Err Abort.Order)
  else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Crew}::fits]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Crew.fits
  (self : firm.crew.Crew) (keys1 : keys.Keys) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.setup
      keys1.name
  if b
  then ok (self.me = keys1.me)
  else ok false

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Crew}::of]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Crew.of
  (self : firm.crew.Crew) (set : Std.U32) :
  Result (Option (Array Std.U8 32#usize))
  := do
  let i ← 1#u32 <<< self.me
  let i1 ← lift (~~~ i)
  let other ← lift (set &&& i1)
  if other != set
  then
    let i2 ← core.num.U32.count_ones other
    if i2 = 1#u32
    then
      let i3 ← lift (other &&& self.preparers)
      if i3 != 0#u32
      then
        let i4 ← core.num.U32.trailing_zeros other
        let i5 ← lift (UScalar.cast .Usize i4)
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) self.pairs i5
        ok (some a)
      else
        let s := alloc.vec.Vec.deref self.sets
        let r ← core.slice.Slice.binary_search core.cmp.OrdU32 s set
        match r with
        | core.result.Result.Ok i4 =>
          let a ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 32#usize)) self.covers i4
          ok (some a)
        | core.result.Result.Err _ => ok none
    else
      let s := alloc.vec.Vec.deref self.sets
      let r ← core.slice.Slice.binary_search core.cmp.OrdU32 s set
      match r with
      | core.result.Result.Ok i3 =>
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) self.covers i3
        ok (some a)
      | core.result.Result.Err _ => ok none
  else
    let s := alloc.vec.Vec.deref self.sets
    let r ← core.slice.Slice.binary_search core.cmp.OrdU32 s set
    match r with
    | core.result.Result.Ok i2 =>
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) self.covers i2
      ok (some a)
    | core.result.Result.Err _ => ok none

/-- [seed_engine::firm::crew::layer]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.layer
  (kid : Array Std.U8 64#usize) (pair : Std.U32) (key : Array Std.U8 32#usize)
  :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice kid)
  let a ← lift (core.num.U32.to_le_bytes pair)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hash.short key (Rust.toStr "seed-engine/firm-layer") s2

/-- [seed_engine::firm::crew::layered]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.layered_loop.body
  (kid : Array Std.U8 64#usize) (others : Slice Std.Usize)
  (asked : Slice Std.U32) (pairs : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Slice (Array Std.U8 32#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    32#usize))) (Slice (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize asked i
    let a ← Slice.index_usize pairs i
    let a1 ← firm.crew.layer kid i1 a
    let i2 ← Slice.index_usize others i
    let s ← Slice.update out i2 a1
    ok (cont (iter1, s))

/-- [seed_engine::firm::crew::layered]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.layered_loop
  (iter : core.ops.range.Range Std.Usize) (kid : Array Std.U8 64#usize)
  (others : Slice Std.Usize) (asked : Slice Std.U32)
  (pairs : Slice (Array Std.U8 32#usize)) (out : Slice (Array Std.U8 32#usize))
  :
  Result (Slice (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, out1) => firm.crew.layered_loop.body kid others asked pairs
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::crew::layered]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.layered
  (kid : Array Std.U8 64#usize) (others : Slice Std.Usize)
  (asked : Slice Std.U32) (pairs : Slice (Array Std.U8 32#usize))
  (out : Slice (Array Std.U8 32#usize)) :
  Result (Slice (Array Std.U8 32#usize))
  := do
  let i := Slice.len others
  firm.crew.layered_loop { start := 0#usize, «end» := i } kid others asked
    pairs out

/-- [seed_engine::firm::crew::layers]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.layers
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let i ← 1#u32 <<< keys1.terms.n
  let i1 ← i - 1#u32
  let i2 ← 1#u32 <<< keys1.me
  let i3 ← lift (~~~ i2)
  let i4 ← lift (i1 &&& i3)
  let others ← program.members i4
  let s := alloc.vec.Vec.deref others
  let asked ← firm.crew.paired keys1.me s (alloc.vec.Vec.new Std.U32)
  let s1 := alloc.vec.Vec.deref asked
  let v ← firm.crew.sums keys1 kid s1
  let pairs ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let a := Array.repeat 32#usize 0#u8
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
      keys1.terms.n
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v1
  let s2 := alloc.vec.Vec.deref others
  let s3 := alloc.vec.Vec.deref asked
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) pairs
  let s4 := alloc.vec.Vec.deref v2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) out
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s6 ← firm.crew.layered kid s2 s3 s4 s5
  let v4 := deref_mut_back1 s6
  ok (deref_mut_back v4)

/-- [seed_engine::firm::crew::apart]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.apart_loop.body
  (v : alloc.vec.Vec Std.U32) (set : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (used : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done used)
  | some «at» =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    let i1 ← lift (i &&& set)
    if i1 = 0#u32
    then let used1 ← alloc.vec.Vec.push used «at»
         ok (cont (iter1, used1))
    else ok (cont (iter1, used))

/-- [seed_engine::firm::crew::apart]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.apart_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (set : Std.U32) (used : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, used1) => firm.crew.apart_loop.body v set iter1 used1)
    (iter, used)

/-- [seed_engine::firm::crew::apart]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.apart
  (keys1 : keys.Keys) (set : Std.U32) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len keys1.sets
  firm.crew.apart_loop { start := 0#usize, «end» := i } keys1.sets set
    (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::sort]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Pieces.sort_loop.body
  (self : firm.crew.Pieces) (keys1 : keys.Keys) (phi : firm.sweep.Table)
  (these : Slice Std.Usize) (order : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K)) (Slice
    k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← Slice.index_usize these l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        keys1.sets i
    let (i2, _, _) ← firm.sweep.Table.of phi i1
    let i3 ← i2 % order
    let (k1, index_mut_back) ← Slice.index_mut_usize sum i3
    let k2 ← firm.crew.Pieces.add self l k1
    let s := index_mut_back k2
    ok (cont (iter1, s))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::sort]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Pieces.sort_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces)
  (keys1 : keys.Keys) (phi : firm.sweep.Table) (these : Slice Std.Usize)
  (order : Std.Usize) (sum : Slice k.K) :
  Result (Slice k.K)
  := do
  loop
    (fun (iter1, sum1) => firm.crew.Pieces.sort_loop.body self keys1 phi these
      order iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::sort]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Pieces.sort
  (self : firm.crew.Pieces) (keys1 : keys.Keys) (phi : firm.sweep.Table)
  (these : Slice Std.Usize) (order : Std.Usize) (sum : Slice k.K) :
  Result (Slice k.K)
  := do
  let i := Slice.len these
  firm.crew.Pieces.sort_loop { start := 0#usize, «end» := i } self keys1 phi
    these order sum

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::sort_all]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.Pieces.sort_all_loop.body
  (keys1 : keys.Keys) (phi : firm.sweep.Table) (set : Std.U32)
  (order : Std.Usize) (used : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces)
  (sum : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.crew.Pieces ×
    (Slice k.K)) (firm.crew.Pieces × (Slice k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some first =>
    let s := alloc.vec.Vec.deref used
    let these ← firm.crew.group s first
    let self1 ← firm.crew.Pieces.key self keys1 these
    let a := Array.repeat 4#usize 0#usize
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ set ]))
    let s2 ← lift (Array.to_slice a)
    let self2 ← firm.crew.Pieces.make self1 none s1 s2
    let sum1 ← firm.crew.Pieces.sort self2 keys1 phi these order sum
    ok (cont (iter1, self2, sum1))

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::sort_all]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.Pieces.sort_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.crew.Pieces)
  (keys1 : keys.Keys) (phi : firm.sweep.Table) (set : Std.U32)
  (order : Std.Usize) (sum : Slice k.K) (used : alloc.vec.Vec Std.Usize) :
  Result (firm.crew.Pieces × (Slice k.K))
  := do
  loop
    (fun (iter1, self1, sum1) => firm.crew.Pieces.sort_all_loop.body keys1 phi
      set order used iter1 self1 sum1)
    (iter, self, sum)

/-- [seed_engine::firm::crew::{seed_engine::firm::crew::Pieces}::sort_all]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.Pieces.sort_all
  (self : firm.crew.Pieces) (keys1 : keys.Keys) (phi : firm.sweep.Table)
  (set : Std.U32) (order : Std.Usize) (sum : Slice k.K) :
  Result (firm.crew.Pieces × (Slice k.K))
  := do
  let used ← firm.crew.apart keys1 set
  let i := alloc.vec.Vec.len used
  let i1 ← core.num.Usize.div_ceil i lanes.LANES
  firm.crew.Pieces.sort_all_loop { start := 0#usize, «end» := i1 } self keys1
    phi set order sum used

/-- [seed_engine::firm::crew::weighed]: loop body 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.crew.weighed_loop.body
  (e : small.Small) (a : Array Std.U8 256#usize) (sum : Slice k.K)
  (iter : core.ops.range.Range Std.Usize) (out : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a1 =>
    let k1 ← Slice.index_usize sum a1
    let i ← Array.index_usize a a1
    let k2 ← k.K.embed e i
    let k3 ← k.K.times k1 k2
    let out1 ← k.K.plus out k3
    ok (cont (iter1, out1))

/-- [seed_engine::firm::crew::weighed]: loop 0:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.crew.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (a : Array Std.U8 256#usize) (sum : Slice k.K) (out : k.K) :
  Result k.K
  := do
  loop
    (fun (iter1, out1) => firm.crew.weighed_loop.body e a sum iter1 out1)
    (iter, out)

/-- [seed_engine::firm::crew::weighed]:
    Source: 'seed-engine/src/firm/crew.rs' -/
@[reducible]
def _root_.seed_engine.firm.crew.weighed
  (e : small.Small) (logs : firm.sweep.Logs) (sum : Slice k.K) :
  Result k.K
  := do
  firm.crew.weighed_loop { start := 0#usize, «end» := logs.order } e 
    logs.exp sum k.K.ZERO

/-- [seed_engine::firm::crew::point]:
    Source: 'seed-engine/src/firm/crew.rs' -/
def _root_.seed_engine.firm.crew.point
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize) (set : Std.U32) :
  Result k.K
  := do
  let e ← keys.Terms.small keys1.terms
  let s ← keys.Terms.small keys1.terms
  let logs ← firm.sweep.Logs.new s
  let phi ← firm.sweep.Table.phi keys1 logs 0#usize
  let pieces1 ← firm.crew.Pieces.new keys1 kid
  let v ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO logs.order
  let sum ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes)) sum
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s2) ← firm.crew.Pieces.sort_all pieces1 keys1 phi set logs.order s1
  let v2 := deref_mut_back1 s2
  let sum1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes)) sum1
  let s3 := alloc.vec.Vec.deref v3
  firm.crew.weighed e logs s3

end seed_engine
