-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.AllocSrcVecMod
import Rust.SeedEngine.Funs.Keys
import Rust.SeedEngine.Funs.Lanes
import Rust.SeedEngine.Funs.Long
import Rust.SeedEngine.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::pieces::SHORT]
    Source: 'seed-engine/src/pieces.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.pieces.SHORT : Std.Usize := 32#usize

/-- [seed_engine::pieces::STACK]
    Source: 'seed-engine/src/pieces.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.pieces.STACK : Result Std.Usize := 1#usize <<< 15#i32

/-- [seed_engine::pieces::{impl core::ops::drop::Drop for seed_engine::pieces::Pieces}::drop]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.Insts.CoreOpsDropDrop.drop
  (self : pieces.Pieces) : Result pieces.Pieces := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.streams
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      16#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.blocks
  ok { self with streams := v, blocks := v1 }

/-- Trait implementation: [seed_engine::pieces::{impl core::ops::drop::Drop for seed_engine::pieces::Pieces}]
    Source: 'seed-engine/src/pieces.rs' -/
@[reducible]
def _root_.seed_engine.pieces.Pieces.Insts.CoreOpsDropDrop : core.ops.drop.Drop pieces.Pieces := {
  drop := pieces.Pieces.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::pieces::{impl seed_engine::ext::Sink for seed_engine::pieces::Words}::take]: loop body 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pieces.Words.Insts.Seed_engineExtSink.take_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← lanes.word bytes i
    let s ← Slice.update «to» i i1
    ok (cont (iter1, s))

/-- [seed_engine::pieces::{impl seed_engine::ext::Sink for seed_engine::pieces::Words}::take]: loop 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop]
def _root_.seed_engine.pieces.Words.Insts.Seed_engineExtSink.take_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («to» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => pieces.Words.Insts.Seed_engineExtSink.take_loop.body
      bytes iter1 to1)
    (iter, «to»)

/-- [seed_engine::pieces::{impl seed_engine::ext::Sink for seed_engine::pieces::Words}::take]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Words.Insts.Seed_engineExtSink.take
  (self : pieces.Words) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result pieces.Words
  := do
  let i ← 2#usize * «at»
  let i1 ← self.from + i
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) self.out { start := i1 }
  let i2 := Slice.len bytes
  let i3 ← i2 / 8#usize
  let («to», index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s { «end» := i3 }
  let i4 := Slice.len «to»
  let to1 ←
    pieces.Words.Insts.Seed_engineExtSink.take_loop
      { start := 0#usize, «end» := i4 } bytes «to»
  let s1 := index_mut_back1 to1
  let v := index_mut_back s1
  ok { self with out := v }

/-- Trait implementation: [seed_engine::pieces::{impl seed_engine::ext::Sink for seed_engine::pieces::Words}]
    Source: 'seed-engine/src/pieces.rs' -/
@[reducible]
def _root_.seed_engine.pieces.Words.Insts.Seed_engineExtSink : ext.Sink pieces.Words := {
  take := pieces.Words.Insts.Seed_engineExtSink.take
}

/-- [seed_engine::pieces::{impl seed_engine::ext::Sink for seed_engine::pieces::Blocks}::take]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Blocks.Insts.Seed_engineExtSink.take
  (self : pieces.Blocks) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result pieces.Blocks
  := do
  let i ← self.from + «at»
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      (Array Std.U8 16#usize)) self.out { start := i }
  let i1 := Slice.len bytes
  let i2 ← i1 / 16#usize
  let (s1, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)) s
      { «end» := i2 }
  let (s2, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s1
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 bytes
  let s4 := as_flattened_mut_back s3
  let s5 := index_mut_back1 s4
  let v := index_mut_back s5
  ok { self with out := v }

/-- Trait implementation: [seed_engine::pieces::{impl seed_engine::ext::Sink for seed_engine::pieces::Blocks}]
    Source: 'seed-engine/src/pieces.rs' -/
@[reducible]
def _root_.seed_engine.pieces.Blocks.Insts.Seed_engineExtSink : ext.Sink pieces.Blocks := {
  take := pieces.Blocks.Insts.Seed_engineExtSink.take
}

/-- [seed_engine::pieces::number]: loop body 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pieces.number_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize))) (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some b =>
    let i ← lift (UScalar.cast .U128 b)
    let a ← lift (core.num.U128.to_le_bytes i)
    let numbers1 ← alloc.vec.Vec.push numbers a
    ok (cont (iter1, numbers1))

/-- [seed_engine::pieces::number]: loop 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop]
def _root_.seed_engine.pieces.number_loop
  (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, numbers1) => pieces.number_loop.body iter1 numbers1)
    (iter, numbers)

/-- [seed_engine::pieces::number]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.number
  (numbers : alloc.vec.Vec (Array Std.U8 16#usize)) (first : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  let i ← first + count
  pieces.number_loop { start := first, «end» := i } numbers

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::new]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.new
  (keys1 : keys.Keys) (name1 : Array Std.U8 64#usize) :
  Result pieces.Pieces
  := do
  let sets ← alloc.vec.CloneVec.clone core.clone.CloneU32 keys1.sets
  let s := alloc.vec.Vec.deref keys1.seeds
  let s1 := alloc.vec.Vec.deref sets
  let streams ← long.keys s s1 program.Use.Release keys1.name name1
  let r ← long.Reader.new keys1.terms.long
  ok
    {
      long := keys1.terms.long,
      sets,
      streams,
      reader := r,
      numbers := (alloc.vec.Vec.new (Array Std.U8 16#usize)),
      blocks := (alloc.vec.Vec.new (Array Std.U8 16#usize)),
      runs := (alloc.vec.Vec.new (Std.Usize × Std.Usize))
    }

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::sets]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.impl.sets
  (self : pieces.Pieces) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.sets)

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::short_runs]: loop body 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pieces.Pieces.short_runs_loop.body
  (v : alloc.vec.Vec (Array Std.U8 16#usize))
  (runs : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64)
  (i : Std.Usize) («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.Usize × Std.Usize) ((alloc.vec.Vec Std.U64) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, i))
  | some i1 =>
    let (_, count) ← Slice.index_usize runs i1
    let (words, from1) ←
      if count < pieces.SHORT
      then
        do
        let i2 ← «from» + count
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            (Array Std.U8 16#usize)) v { start := «from», «end» := i2 }
        let s1 ← core.slice.SliceArray.as_flattened s
        let words1 ←
          pieces.Words.Insts.Seed_engineExtSink.take { out := v1, «from» := i }
            0#usize s1
        let from2 ← «from» + count
        ok (words1, from2)
      else ok (({ out := v1, «from» := i } : pieces.Words), «from»)
    let i2 ← 2#usize * count
    let i3 ← words.from + i2
    ok (cont (iter1, words.out, i3, from1))

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::short_runs]: loop 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop]
def _root_.seed_engine.pieces.Pieces.short_runs_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize))
  (runs : Slice (Std.Usize × Std.Usize)) (v1 : alloc.vec.Vec Std.U64)
  (i : Std.Usize) («from» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × Std.Usize)
  := do
  loop
    (fun (iter1, v2, i1, from1) => pieces.Pieces.short_runs_loop.body v runs
      iter1 v2 i1 from1)
    (iter, v1, i, «from»)

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::short_runs]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.short_runs
  (self : pieces.Pieces) (cipher : ext.Cipher)
  (runs : Slice (Std.Usize × Std.Usize)) (words : pieces.Words) :
  Result (pieces.Pieces × pieces.Words)
  := do
  let len := alloc.vec.Vec.len self.numbers
  let i := alloc.vec.Vec.len self.blocks
  let v ←
    if i < len
    then
      do
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
          16#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          self.blocks
      let a := Array.repeat 16#usize 0#u8
      let i1 ← 2#usize * len
      alloc.vec.from_elem (core.clone.CloneArray 16#usize core.clone.CloneU8) a
        i1
    else ok self.blocks
  let s := alloc.vec.Vec.deref self.numbers
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U8 16#usize)) v { «end» := len }
  let s2 ← ext.Cipher.encrypt cipher s s1
  let i1 := Slice.len runs
  let v1 := index_mut_back s2
  let (v2, i2) ←
    pieces.Pieces.short_runs_loop { start := 0#usize, «end» := i1 } v1 runs
      words.out 0#usize 0#usize
  ok ({ self with blocks := v1 }, { out := v2, «from» := i2 })

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::long_runs]: loop body 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pieces.Pieces.long_runs_loop.body
  (cipher : ext.Cipher) (runs : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) (words : pieces.Words) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize)) × pieces.Words) ((alloc.vec.Vec (Array Std.U8 16#usize))
    × pieces.Words))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, words))
  | some i =>
    let (first, _) ← Slice.index_usize runs i
    let (_, count) ← Slice.index_usize runs i
    let (v1, words1) ←
      if count >= pieces.SHORT
      then
        do
        let i1 ← lift (UScalar.cast .U64 first)
        let words2 ←
          ext.Cipher.pour pieces.Words.Insts.Seed_engineExtSink cipher i1 count
            words
        ok (v, words2)
      else do
           let v2 ← pieces.number v first count
           ok (v2, words)
    let i1 ← 2#usize * count
    let i2 ← words1.from + i1
    ok (cont (iter1, v1, { words1 with «from» := i2 }))

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::long_runs]: loop 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop]
def _root_.seed_engine.pieces.Pieces.long_runs_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) (cipher : ext.Cipher)
  (runs : Slice (Std.Usize × Std.Usize)) (words : pieces.Words) :
  Result ((alloc.vec.Vec (Array Std.U8 16#usize)) × pieces.Words)
  := do
  loop
    (fun (iter1, v1, words1) => pieces.Pieces.long_runs_loop.body cipher runs
      iter1 v1 words1)
    (iter, v, words)

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::long_runs]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.long_runs
  (self : pieces.Pieces) (cipher : ext.Cipher)
  (runs : Slice (Std.Usize × Std.Usize)) (words : pieces.Words) :
  Result (pieces.Pieces × pieces.Words)
  := do
  let v ← alloc.vec.Vec.clear Global self.numbers
  let i := Slice.len runs
  let (v1, words1) ←
    pieces.Pieces.long_runs_loop { start := 0#usize, «end» := i } v cipher runs
      words
  ok ({ self with numbers := v1 }, words1)

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::read]: loop body 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pieces.Pieces.read_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize)
  (runs : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (r : long.Reader)
  (v1 : alloc.vec.Vec Std.U64) (i : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × long.Reader ×
    (alloc.vec.Vec Std.U64) × Std.Usize) (long.Reader × (alloc.vec.Vec
    Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, v1))
  | some i1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v «at»
    let (i2, _) ← Slice.index_usize runs i1
    let (_, i3) ← Slice.index_usize runs i1
    let (r1, words) ←
      long.Reader.pour pieces.Words.Insts.Seed_engineExtSink r a i2 i3
        { out := v1, «from» := i }
    let (_, i4) ← Slice.index_usize runs i1
    let i5 ← 2#usize * i4
    let i6 ← words.from + i5
    ok (cont (iter1, r1, words.out, i6))

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::read]: loop 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop]
def _root_.seed_engine.pieces.Pieces.read_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (r : long.Reader)
  («at» : Std.Usize) (runs : Slice (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec Std.U64) (i : Std.Usize) :
  Result (long.Reader × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, r1, v2, i1) => pieces.Pieces.read_loop.body v «at» runs iter1
      r1 v2 i1)
    (iter, r, v1, i)

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::read]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.read
  (self : pieces.Pieces) («at» : Std.Usize)
  (runs : Slice (Std.Usize × Std.Usize)) (out : alloc.vec.Vec Std.U64) :
  Result (pieces.Pieces × (alloc.vec.Vec Std.U64))
  := do
  let (v, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) out
  let b ← keys.Long.Insts.CoreCmpPartialEqLong.eq self.long keys.Long.Keccak
  if b
  then
    let i := Slice.len runs
    let (r, out1) ←
      pieces.Pieces.read_loop { start := 0#usize, «end» := i } self.streams
        self.reader «at» runs v 0#usize
    ok ({ self with reader := r }, out1)
  else
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.streams «at»
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 32#usize }
    let cipher ← ext.Cipher.new s
    let (self1, words) ←
      pieces.Pieces.long_runs self cipher runs { out := v, «from» := 0#usize }
    let (self2, words1) ← pieces.Pieces.short_runs self1 cipher runs words
    ok (self2, words1.out)

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::fix]: loop body 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pieces.Pieces.fix_loop.body
  (runs : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize))) (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (i1, _) ← Slice.index_usize runs i
    let (_, i2) ← Slice.index_usize runs i
    let v1 ← pieces.number v i1 i2
    ok (cont (iter1, v1))

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::fix]: loop 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop]
def _root_.seed_engine.pieces.Pieces.fix_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize))
  (runs : Slice (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, v1) => pieces.Pieces.fix_loop.body runs iter1 v1)
    (iter, v)

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::fix]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.fix
  (self : pieces.Pieces) (runs : Slice (Std.Usize × Std.Usize)) :
  Result pieces.Pieces
  := do
  let v ← alloc.vec.Vec.clear Global self.numbers
  let i := Slice.len runs
  let v1 ← pieces.Pieces.fix_loop { start := 0#usize, «end» := i } v runs
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      16#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.blocks
  let a := Array.repeat 16#usize 0#u8
  let i1 := alloc.vec.Vec.len v1
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 16#usize core.clone.CloneU8) a
      i1
  let v3 ← alloc.slice.Slice.to_vec (BuiltinClone (Std.Usize × Std.Usize)) runs
  ok { self with numbers := v1, blocks := v2, runs := v3 }

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::fill]: loop body 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pieces.Pieces.fill_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : long.Reader)
  (v2 : alloc.vec.Vec (Array Std.U8 16#usize)) (i : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × long.Reader ×
    (alloc.vec.Vec (Array Std.U8 16#usize)) × Std.Usize) (long.Reader ×
    (alloc.vec.Vec (Array Std.U8 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, v2))
  | some i1 =>
    let (first, count) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v1 i1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v «at»
    let (r1, blocks) ←
      long.Reader.pour pieces.Blocks.Insts.Seed_engineExtSink r a first count
        { out := v2, «from» := i }
    let i2 ← blocks.from + count
    ok (cont (iter1, r1, blocks.out, i2))

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::fill]: loop 0:
    Source: 'seed-engine/src/pieces.rs' -/
@[rust_loop]
def _root_.seed_engine.pieces.Pieces.fill_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (r : long.Reader)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U8 16#usize)) (i : Std.Usize) :
  Result (long.Reader × (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  loop
    (fun (iter1, r1, v3, i1) => pieces.Pieces.fill_loop.body v v1 «at» iter1 r1
      v3 i1)
    (iter, r, v2, i)

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::fill]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.fill
  (self : pieces.Pieces) («at» : Std.Usize) : Result pieces.Pieces := do
  let b ← keys.Long.Insts.CoreCmpPartialEqLong.eq self.long keys.Long.Aes
  if b
  then
    let len := alloc.vec.Vec.len self.numbers
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.streams «at»
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 32#usize }
    let c ← ext.Cipher.new s
    let s1 := alloc.vec.Vec.deref self.numbers
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        (Array Std.U8 16#usize)) self.blocks { «end» := len }
    let s3 ← ext.Cipher.encrypt c s1 s2
    let v := index_mut_back s3
    ok { self with blocks := v }
  else
    let (v, _) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.U8
        16#usize)) self.blocks
    let i := alloc.vec.Vec.len self.runs
    let (r, v1) ←
      pieces.Pieces.fill_loop { start := 0#usize, «end» := i } self.streams
        self.reader self.runs «at» v 0#usize
    ok { self with reader := r, blocks := v1 }

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::filled]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.filled (self : pieces.Pieces) : Result (Slice Std.U8) := do
  let i := alloc.vec.Vec.len self.numbers
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.U8 16#usize)) self.blocks { «end» := i }
  core.slice.SliceArray.as_flattened s

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::spare]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.spare
  (self : pieces.Pieces) («at» : Std.Usize) (string : Std.Usize) :
  Result Std.U32
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.streams «at»
  long.spare self.long a string false

/-- [seed_engine::pieces::{seed_engine::pieces::Pieces}::spare_under]:
    Source: 'seed-engine/src/pieces.rs' -/
def _root_.seed_engine.pieces.Pieces.spare_under
  (self : pieces.Pieces) («at» : Std.Usize) (string : Std.Usize)
  (room : Std.U64) :
  Result Std.U64
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.streams «at»
  long.spare_under self.long a string room

end seed_engine
