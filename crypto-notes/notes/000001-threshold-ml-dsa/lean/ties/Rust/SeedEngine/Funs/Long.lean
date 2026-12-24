-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.Fp
import Rust.SeedEngine.Funs.Hash
import Rust.SeedEngine.Funs.Keys
import Rust.SeedEngine.Funs.Lanes
import Rust.SeedEngine.Funs.Prime
import Rust.SeedEngine.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::long::PAGE]
    Source: 'seed-engine/src/long.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.long.PAGE : Std.Usize := 68#usize

/-- [seed_engine::long::SIDE]
    Source: 'seed-engine/src/long.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.long.SIDE : Std.Usize := 64#usize

/-- [seed_engine::long::prefix]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.prefix (stream : program.Use) : Result (Array Std.U64 25#usize) := do
  match stream with
  | program.Use.Source =>
    lanes.prefix (Rust.toStr "KMAC") (Rust.toStr "seed-engine/source")
  | program.Use.Mask => lanes.prefix (Rust.toStr "KMAC") (Rust.toStr "seed-engine/mask")
  | program.Use.Blind =>
    lanes.prefix (Rust.toStr "KMAC") (Rust.toStr "seed-engine/blind")
  | program.Use.Release =>
    lanes.prefix (Rust.toStr "KMAC") (Rust.toStr "seed-engine/release")
  | program.Use.RunMask =>
    lanes.prefix (Rust.toStr "KMAC") (Rust.toStr "seed-engine/runmask")
  | program.Use.RunBlind =>
    lanes.prefix (Rust.toStr "KMAC") (Rust.toStr "seed-engine/runblind")

/-- [seed_engine::long::keys]: loop body 1:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.keys_loop0_loop0.body
  (seeds : Slice (Array Std.U8 32#usize)) («at» : Std.Usize)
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
    let i ← «at» + l
    let a ← Slice.index_usize seeds i
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let key1 := index_mut_back s2
    let states1 ← lanes.States.absorb states l key1
    ok (cont (iter1, states1, key1))

/-- [seed_engine::long::keys]: loop 1:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.keys_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (seeds : Slice (Array Std.U8 32#usize)) (states : lanes.States)
  (key : Array Std.U8 136#usize) («at» : Std.Usize) :
  Result (lanes.States × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, states1, key1) => long.keys_loop0_loop0.body seeds «at» iter1
      states1 key1)
    (iter, states, key)

/-- [seed_engine::long::keys]: loop body 2:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.keys_loop0_loop1.body
  (sets : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (input : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize)) (lanes.States × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, input))
  | some l =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) input
        { start := 64#usize, «end» := 68#usize }
    let i ← «at» + l
    let i1 ← Slice.index_usize sets i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let input1 := index_mut_back s2
    let states1 ← lanes.States.absorb states l input1
    ok (cont (iter1, states1, input1))

/-- [seed_engine::long::keys]: loop 2:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.keys_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (sets : Slice Std.U32)
  (states : lanes.States) (input : Array Std.U8 136#usize) («at» : Std.Usize) :
  Result (lanes.States × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, states1, input1) => long.keys_loop0_loop1.body sets «at» iter1
      states1 input1)
    (iter, states, input)

/-- [seed_engine::long::keys]: loop body 4:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.keys_loop0_loop2_loop0.body
  (states : lanes.States) («at» : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (lanes.States × (alloc.vec.Vec (Array Std.U8
    64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, out))
  | some w =>
    let i ← «at» + l
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i
    let i1 ← 8#usize * w
    let i2 ← 8#usize * w
    let i3 ← i2 + 8#usize
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i1, «end» := i3 }
    let a1 ← Array.index_usize states.words w
    let i4 ← Array.index_usize a1 l
    let a2 ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a2)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a3 := index_mut_back1 s2
    let out1 := index_mut_back a3
    ok (cont (iter1, out1))

/-- [seed_engine::long::keys]: loop 4:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.keys_loop0_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize)
  (l : Std.Usize) :
  Result (lanes.States × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, out1) => long.keys_loop0_loop2_loop0.body states «at» l iter1
      out1)
    (iter, out)

/-- [seed_engine::long::keys]: loop body 3:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.keys_loop0_loop2.body
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (states : lanes.States) (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) (lanes.States × (alloc.vec.Vec
    (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, out))
  | some l =>
    let (states1, out1) ←
      long.keys_loop0_loop2_loop0 { start := 0#usize, «end» := 8#usize } states
        out «at» l
    ok (cont (iter1, states1, out1))

/-- [seed_engine::long::keys]: loop 3:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.keys_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result (lanes.States × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, states1, out1) => long.keys_loop0_loop2.body «at» iter1
      states1 out1)
    (iter, states, out)

/-- [seed_engine::long::keys]: loop body 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.keys_loop0.body
  (seeds : Slice (Array Std.U8 32#usize)) (sets : Slice Std.U32)
  (start : Array Std.U64 25#usize) (states : lanes.States)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (key : Array Std.U8 136#usize)
  (input : Array Std.U8 136#usize) («at» : Std.Usize) :
  Result (ControlFlow (lanes.States × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    (Array Std.U8 136#usize) × (Array Std.U8 136#usize) × Std.Usize)
    ((alloc.vec.Vec (Array Std.U8 64#usize)) × (Array Std.U8 136#usize)))
  := do
  let i := Slice.len seeds
  if «at» < i
  then
    let i1 := Slice.len seeds
    let i2 ← i1 - «at»
    let here ←
      if i2 < lanes.LANES
      then let i3 := Slice.len seeds
           i3 - «at»
      else ok lanes.LANES
    let states1 ← lanes.States.start states start
    let (states2, key1) ←
      long.keys_loop0_loop0 { start := 0#usize, «end» := here } seeds states1
        key «at»
    let states3 ← lanes.States.permute states2
    let (states4, input1) ←
      long.keys_loop0_loop1 { start := 0#usize, «end» := here } sets states3
        input «at»
    let states5 ← lanes.States.permute states4
    let (states6, out1) ←
      long.keys_loop0_loop2 { start := 0#usize, «end» := here } states5 out
        «at»
    let at1 ← «at» + lanes.LANES
    ok (cont (states6, out1, key1, input1, at1))
  else ok (done (out, key))

/-- [seed_engine::long::keys]: loop 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.keys_loop0
  (seeds : Slice (Array Std.U8 32#usize)) (sets : Slice Std.U32)
  (start : Array Std.U64 25#usize) (states : lanes.States)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (key : Array Std.U8 136#usize)
  (input : Array Std.U8 136#usize) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (Array Std.U8 136#usize))
  := do
  loop
    (fun (states1, out1, key1, input1, at1) => long.keys_loop0.body seeds sets
      start states1 out1 key1 input1 at1)
    (states, out, key, input, «at»)

/-- [seed_engine::long::keys]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.keys
  (seeds : Slice (Array Std.U8 32#usize)) (sets : Slice Std.U32)
  (stream : program.Use) (setup1 : Array Std.U8 64#usize)
  (rid : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let start ← long.prefix stream
  let states ← lanes.States.new
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len seeds
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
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
  let s4 ← lift (Array.to_slice setup1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let input1 := index_mut_back1 s5
  let (s6, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) input1
      { start := 68#usize, «end» := 132#usize }
  let s7 ← lift (Array.to_slice rid)
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let input2 := index_mut_back2 s8
  let (s9, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) input2
      { start := 132#usize }
  let s10 ← lift (Array.to_slice lanes.INPUT_TAIL)
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  let input3 := index_mut_back3 s11
  let key1 := index_mut_back s2
  let (out1, key2) ←
    long.keys_loop0 seeds sets start states out key1 input3 0#usize
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) key2
  ok out1

/-- [seed_engine::long::{impl core::ops::drop::Drop for seed_engine::long::Reader}::drop]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.Reader.Insts.CoreOpsDropDrop.drop
  (self : long.Reader) : Result long.Reader := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.pages
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      16#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.blocks
  ok { self with pages := v, blocks := v1 }

/-- [seed_engine::long::first_good]: loop body 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.first_good_loop.body
  (bytes : Slice Std.U8) (bits : Std.U32) («end» : Std.U32)
  (out : Option Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((Option Std.U32) × Std.Usize) (Option Std.U32))
  := do
  let i := Slice.len bytes
  if «at» < i
  then
    let i1 ← Slice.index_usize bytes «at»
    let i2 ← «at» + 1#usize
    let i3 ← Slice.index_usize bytes i2
    let i4 ← «at» + 2#usize
    let i5 ← Slice.index_usize bytes i4
    let i6 ← «at» + 3#usize
    let i7 ← Slice.index_usize bytes i6
    let i8 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i3, i5, i7 ]))
    let x ← lift (i8 &&& bits)
    let at1 ← «at» + 4#usize
    let b ← ct.open core.core.marker.CopyBool (x < «end»)
    if b
    then let at2 := Slice.len bytes
         ok (cont (some x, at2))
    else ok (cont (out, at1))
  else ok (done out)

/-- [seed_engine::long::first_good]: loop 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.first_good_loop
  (bytes : Slice Std.U8) (out : Option Std.U32) («at» : Std.Usize)
  (bits : Std.U32) («end» : Std.U32) :
  Result (Option Std.U32)
  := do
  loop
    (fun (out1, at1) => long.first_good_loop.body bytes bits «end» out1 at1)
    (out, «at»)

/-- [seed_engine::long::first_good]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.first_good
  (bytes : Slice Std.U8) (short : Bool) : Result (Option Std.U32) := do
  let (bits, «end») ←
    if short
    then ok (1023#u32, fp.MOD)
    else do
         let i ← 1#u32 <<< 23#i32
         let i1 ← i - 1#u32
         ok (i1, mldsa.ring.Q)
  long.first_good_loop bytes none 0#usize bits «end»

/-- Trait implementation: [seed_engine::long::{impl core::ops::drop::Drop for seed_engine::long::Reader}]
    Source: 'seed-engine/src/long.rs' -/
@[reducible]
def _root_.seed_engine.long.Reader.Insts.CoreOpsDropDrop : core.ops.drop.Drop long.Reader := {
  drop := long.Reader.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::long::{seed_engine::long::Reader}::new]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.Reader.new (long1 : keys.Long) : Result long.Reader := do
  let start ← lanes.prefix (Rust.toStr "") (Rust.toStr "seed-engine/long")
  let i ← Array.index_usize start 10#usize
  let i1 ← lift (i ^^^ 4#u64)
  let start1 ← Array.update start 10#usize i1
  let i2 ← 128#u64 <<< 56#i32
  let i3 ← Array.index_usize start1 16#usize
  let i4 ← lift (i3 ^^^ i2)
  let start2 ← Array.update start1 16#usize i4
  let a := Array.repeat 16#usize 0#u8
  let numbers ←
    alloc.vec.from_elem (core.clone.CloneArray 16#usize core.clone.CloneU8) a
      long.SIDE
  let a1 := Array.repeat 16#usize 0#u8
  let blocks ←
    alloc.vec.from_elem (core.clone.CloneArray 16#usize core.clone.CloneU8) a1
      long.SIDE
  let s ← lanes.States.new
  let i5 ← 16#usize * long.PAGE
  let i6 ← i5 * lanes.LANES
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i6
  ok
    { long := long1, start := start2, states := s, pages := v, numbers, blocks
    }

/-- [seed_engine::long::{seed_engine::long::Reader}::chunk]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.Reader.chunk
  (self : long.Reader) (strings : Bool) : Result Std.Usize := do
  let b ← keys.Long.Insts.CoreCmpPartialEqLong.eq self.long keys.Long.Aes
  let half ← if b
             then ok 960#usize
             else 16#usize * long.PAGE
  if strings
  then ok half
  else 2#usize * half

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop body 1:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.turn_loop0_loop0.body
  (key : Array Std.U8 64#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States)
    lanes.States)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some w =>
    let s1 ← lift (Array.to_slice key)
    let i ← lanes.word s1 w
    let a ← Array.index_usize s.words w
    let i1 ← Array.index_usize a l
    let i2 ← lift (i1 ^^^ i)
    let (a1, index_mut_back) ← Array.index_mut_usize s.words w
    let a2 ← Array.update a1 l i2
    let a3 := index_mut_back a2
    ok (cont (iter1, { s with words := a3 }))

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop 1:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.turn_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (key : Array Std.U8 64#usize) (l : Std.Usize) :
  Result lanes.States
  := do
  loop
    (fun (iter1, s1) => long.Reader.turn_loop0_loop0.body key l iter1 s1)
    (iter, s)

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop body 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.turn_loop0.body
  (key : Array Std.U8 64#usize) (low : Array Std.U64 4#usize) (high : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States)
    lanes.States)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let s1 ←
      long.Reader.turn_loop0_loop0 { start := 0#usize, «end» := 8#usize } s key
        l
    let i ← Array.index_usize low l
    let a ← Array.index_usize s1.words 8#usize
    let i1 ← Array.index_usize a l
    let i2 ← lift (i1 ^^^ i)
    let (a1, index_mut_back) ← Array.index_mut_usize s1.words 8#usize
    let a2 ← Array.update a1 l i2
    let a3 := index_mut_back a2
    let a4 ← Array.index_usize a3 9#usize
    let i3 ← Array.index_usize a4 l
    let i4 ← lift (i3 ^^^ high)
    let (a5, index_mut_back1) ← Array.index_mut_usize a3 9#usize
    let a6 ← Array.update a5 l i4
    let a7 := index_mut_back1 a6
    ok (cont (iter1, { s1 with words := a7 }))

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.turn_loop0
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (key : Array Std.U8 64#usize) (low : Array Std.U64 4#usize) (high : Std.U64)
  :
  Result lanes.States
  := do
  loop
    (fun (iter1, s1) => long.Reader.turn_loop0.body key low high iter1 s1)
    (iter, s)

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop body 4:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.turn_loop1_loop0_loop0.body
  (s : lanes.States) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (page : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (lanes.States × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, page))
  | some w =>
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) page
        { start := i, «end» := i2 }
    let a ← Array.index_usize s.words w
    let i3 ← Array.index_usize a l
    let a1 ← lift (core.num.U64.to_le_bytes i3)
    let s2 ← lift (Array.to_slice a1)
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let page1 := index_mut_back s3
    ok (cont (iter1, page1))

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop 4:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.turn_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States) (l : Std.Usize)
  (page : Slice Std.U8) :
  Result (lanes.States × (Slice Std.U8))
  := do
  loop
    (fun (iter1, page1) => long.Reader.turn_loop1_loop0_loop0.body s l iter1
      page1)
    (iter, page)

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop body 3:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.turn_loop1_loop0.body
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States ×
    (alloc.vec.Vec Std.U8)) (lanes.States × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, v))
  | some l =>
    let i ← 16#usize * long.PAGE
    let i1 ← i * l
    let i2 ← 8#usize * lanes.WORDS
    let i3 ← i2 * b
    let i4 ← i1 + i3
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := i4 }
    let i5 ← 8#usize * lanes.WORDS
    let (page, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s1
        { «end» := i5 }
    let (s2, page1) ←
      long.Reader.turn_loop1_loop0_loop0
        { start := 0#usize, «end» := lanes.WORDS } s l page
    let s3 := index_mut_back1 page1
    let v1 := index_mut_back s3
    ok (cont (iter1, s2, v1))

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop 3:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.turn_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (v : alloc.vec.Vec Std.U8) (b : Std.Usize) :
  Result (lanes.States × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, s1, v1) => long.Reader.turn_loop1_loop0.body b iter1 s1 v1)
    (iter, s, v)

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop body 2:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.turn_loop1.body
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States ×
    (alloc.vec.Vec Std.U8)) (lanes.States × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, v))
  | some b =>
    let s1 ← lanes.States.permute s
    let (s2, v1) ←
      long.Reader.turn_loop1_loop0 { start := 0#usize, «end» := lanes.LANES }
        s1 v b
    ok (cont (iter1, s2, v1))

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]: loop 2:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.turn_loop1
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (v : alloc.vec.Vec Std.U8) :
  Result (lanes.States × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, s1, v1) => long.Reader.turn_loop1.body iter1 s1 v1)
    (iter, s, v)

/-- [seed_engine::long::{seed_engine::long::Reader}::turn]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.Reader.turn
  (self : long.Reader) (key : Array Std.U8 64#usize)
  (low : Array Std.U64 4#usize) (high : Std.U64) (blocks : Std.Usize) :
  Result long.Reader
  := do
  let s ← lanes.States.start self.states self.start
  let s1 ←
    long.Reader.turn_loop0 { start := 0#usize, «end» := lanes.LANES } s key low
      high
  let (s2, v) ←
    long.Reader.turn_loop1 { start := 0#usize, «end» := blocks } s1 self.pages
  ok { self with states := s2, pages := v }

/-- [seed_engine::long::{seed_engine::long::Reader}::pour]: loop body 1:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.pour_loop0_loop0.body
  (first : Std.Usize) (done1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (numbers : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some l =>
    let i ← first + done1
    let i1 ← i / long.PAGE
    let i2 ← i1 + l
    let i3 ← lift (UScalar.cast .U64 i2)
    let a ← Array.update numbers l i3
    ok (cont (iter1, a))

/-- [seed_engine::long::{seed_engine::long::Reader}::pour]: loop 1:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.pour_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (done1 : Std.Usize) (numbers : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, numbers1) => long.Reader.pour_loop0_loop0.body first done1
      iter1 numbers1)
    (iter, numbers)

/-- [seed_engine::long::{seed_engine::long::Reader}::pour]: loop body 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.pour_loop0.body
  {S : Type} (extSinkInst : ext.Sink S) (key : Array Std.U8 64#usize)
  (first : Std.Usize) (count : Std.Usize) (l : keys.Long)
  (a : Array Std.U64 25#usize) (s : lanes.States) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 16#usize)) (sink : S) (done1 : Std.Usize) :
  Result (ControlFlow (keys.Long × (Array Std.U64 25#usize) × lanes.States ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array Std.U8 16#usize)) ×
    (alloc.vec.Vec (Array Std.U8 16#usize)) × S × Std.Usize) (keys.Long ×
    (Array Std.U64 25#usize) × lanes.States × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec (Array Std.U8 16#usize)) × (alloc.vec.Vec (Array Std.U8
    16#usize)) × S))
  := do
  if done1 < count
  then
    let i ← first + done1
    let skip ← i % long.PAGE
    let i1 ← count - done1
    let i2 ← long.PAGE * lanes.LANES
    let i3 ← i2 - skip
    let here ←
      if i1 < i3
      then count - done1
      else do
           let i4 ← long.PAGE * lanes.LANES
           i4 - skip
    let i4 ← skip + here
    let reach ← if i4 < long.PAGE
                then skip + here
                else ok long.PAGE
    let numbers := Array.repeat 4#usize 0#u64
    let numbers1 ←
      long.Reader.pour_loop0_loop0 { start := 0#usize, «end» := lanes.LANES }
        first done1 numbers
    let i5 ← 2#usize * reach
    let i6 ← core.num.Usize.div_ceil i5 lanes.WORDS
    let self ←
      long.Reader.turn
        {
          long := l,
          start := a,
          states := s,
          pages := v,
          numbers := v1,
          blocks := v2
        } key numbers1 0#u64 i6
    let i7 ← 16#usize * skip
    let i8 ← skip + here
    let i9 ← 16#usize * i8
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.pages { start := i7, «end» := i9 }
    let sink1 ← extSinkInst.take sink done1 s1
    let done2 ← done1 + here
    ok (cont (self.long, self.start, self.states, self.pages, self.numbers,
      self.blocks, sink1, done2))
  else ok (done (l, a, s, v, v1, v2, sink))

/-- [seed_engine::long::{seed_engine::long::Reader}::pour]: loop 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.pour_loop0
  {S : Type} (extSinkInst : ext.Sink S) (l : keys.Long)
  (a : Array Std.U64 25#usize) (s : lanes.States) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 16#usize)) (key : Array Std.U8 64#usize)
  (first : Std.Usize) (count : Std.Usize) (sink : S) (done1 : Std.Usize) :
  Result (keys.Long × (Array Std.U64 25#usize) × lanes.States × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Array Std.U8 16#usize)) × (alloc.vec.Vec (Array
    Std.U8 16#usize)) × S)
  := do
  loop
    (fun (l1, a1, s1, v3, v4, v5, sink1, done2) => long.Reader.pour_loop0.body
      extSinkInst key first count l1 a1 s1 v3 v4 v5 sink1 done2)
    (l, a, s, v, v1, v2, sink, done1)

/-- [seed_engine::long::{seed_engine::long::Reader}::pour]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.Reader.pour
  {S : Type} (extSinkInst : ext.Sink S) (self : long.Reader)
  (key : Array Std.U8 64#usize) (first : Std.Usize) (count : Std.Usize)
  (sink : S) :
  Result (long.Reader × S)
  := do
  let b ← keys.Long.Insts.CoreCmpPartialEqLong.eq self.long keys.Long.Aes
  if b
  then
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) key
        { «end» := 32#usize }
    let c ← ext.Cipher.new s
    let i ← lift (UScalar.cast .U64 first)
    let sink1 ← ext.Cipher.pour extSinkInst c i count sink
    ok (self, sink1)
  else
    let (l, a, s, v, v1, v2, sink1) ←
      long.Reader.pour_loop0 extSinkInst self.long self.start self.states
        self.pages self.numbers self.blocks key first count sink 0#usize
    ok
      ({
         long := l,
         start := a,
         states := s,
         pages := v,
         numbers := v1,
         blocks := v2
       }, sink1)

/-- [seed_engine::long::spares]: loop body 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.spares_loop.body
  («at» : Std.Usize) (short : Bool) (iter : core.ops.range.Range Std.Usize)
  (counters : Array (Array Std.U8 16#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    16#usize) 8#usize)) (Array (Array Std.U8 16#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done counters)
  | some a =>
    let i ← lift (UScalar.cast .U128 a)
    let i1 ← i + 1#u128
    let i2 ← lift (UScalar.cast_fromBool .U128 short)
    let i3 ← 8#u128 * i2
    let i4 ← i1 + i3
    let i5 ← i4 <<< 64#i32
    let i6 ← lift (UScalar.cast .U128 «at»)
    let i7 ← lift (i5 ||| i6)
    let a1 ← lift (core.num.U128.to_le_bytes i7)
    let a2 ← Array.update counters a a1
    ok (cont (iter1, a2))

/-- [seed_engine::long::spares]: loop 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.spares_loop
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) (short : Bool)
  (counters : Array (Array Std.U8 16#usize) 8#usize) :
  Result (Array (Array Std.U8 16#usize) 8#usize)
  := do
  loop
    (fun (iter1, counters1) => long.spares_loop.body «at» short iter1
      counters1)
    (iter, counters)

/-- [seed_engine::long::spares]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.spares
  (long1 : keys.Long) (key : Array Std.U8 64#usize) («at» : Std.Usize)
  (short : Bool) (held : Array (Array Std.U8 16#usize) 8#usize) :
  Result (Array (Array Std.U8 16#usize) 8#usize)
  := do
  match long1 with
  | keys.Long.Aes =>
    let a := Array.repeat 16#usize 0#u8
    let counters := Array.repeat 8#usize a
    let counters1 ←
      long.spares_loop { start := 0#usize, «end» := 8#usize } «at» short
        counters
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) key
        { «end» := 32#usize }
    let c ← ext.Cipher.new s
    let s1 ← lift (Array.to_slice counters1)
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut held)
    let s3 ← ext.Cipher.encrypt c s1 s2
    ok (to_slice_mut_back s3)
  | keys.Long.Keccak =>
    let i ← lift (UScalar.cast_fromBool .U128 short)
    let i1 ← 1#u128 + i
    let i2 ← i1 <<< 64#i32
    let i3 ← lift (UScalar.cast .U128 «at»)
    let i4 ← lift (i2 ||| i3)
    let number ← lift (core.num.U128.to_le_bytes i4)
    let s ← lift (Array.to_slice key)
    let s1 ← lift (Array.to_slice number)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let s3 ← hash.oracle (Rust.toStr "seed-engine/long") s2
    let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut held)
    let (s5, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s4
    let (_, s6) ← mldsa.keccak.Stream.squeeze s3 s5
    let s7 := as_flattened_mut_back s6
    ok (to_slice_mut_back s7)

/-- [seed_engine::long::spare]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.spare
  (long1 : keys.Long) (key : Array Std.U8 64#usize) («at» : Std.Usize)
  (short : Bool) :
  Result Std.U32
  := do
  let a := Array.repeat 16#usize 0#u8
  let held := Array.repeat 8#usize a
  let held1 ← long.spares long1 key «at» short held
  let s ← lift (Array.to_slice held1)
  let s1 ← core.slice.SliceArray.as_flattened s
  let o ← long.first_good s1 short
  let out ← lift (core.option.Option.unwrap_or o 0#u32)
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) held1
  ok out

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop body 1:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.pour_strings_loop0_loop0.body
  {S : Type} (StringsInst : long.Strings S) (sink : S) (done1 : Std.Usize)
  (first_string : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize))) (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let s ← StringsInst.refused sink
    let i1 ← done1 + i
    let i2 ← Slice.index_usize s i1
    let «at» ← first_string + i2
    let b ← StringsInst.SHORT
    let i3 ← lift (UScalar.cast_fromBool .U128 b)
    let i4 ← 8#u128 * i3
    let i5 ← 1#u128 + i4
    let i6 ← i5 <<< 64#i32
    let i7 ← lift (UScalar.cast .U128 «at»)
    let i8 ← lift (i6 ||| i7)
    let a ← lift (core.num.U128.to_le_bytes i8)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 16#usize)) v i
    let v1 := index_mut_back a
    ok (cont (iter1, v1))

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop 1:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.pour_strings_loop0_loop0
  {S : Type} (StringsInst : long.Strings S)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) (sink : S) (done1 : Std.Usize)
  (first_string : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, v1) => long.Reader.pour_strings_loop0_loop0.body StringsInst
      sink done1 first_string iter1 v1)
    (iter, v)

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop body 2:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.pour_strings_loop0_loop1.body
  {S : Type} (StringsInst : long.Strings S)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) (key : Array Std.U8 64#usize)
  (done1 : Std.Usize) (first_string : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sink : S) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × S) S)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sink)
  | some i =>
    let s ← StringsInst.refused sink
    let i1 ← done1 + i
    let i2 ← Slice.index_usize s i1
    let «at» ← first_string + i2
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        16#usize)) v i
    let s1 ← lift (Array.to_slice a)
    let b ← StringsInst.SHORT
    let o1 ← long.first_good s1 b
    match o1 with
    | none =>
      let i3 ← done1 + i
      let b1 ← StringsInst.SHORT
      let i4 ← long.spare keys.Long.Aes key «at» b1
      let sink1 ← StringsInst.replace sink i3 i4
      ok (cont (iter1, sink1))
    | some x =>
      let i3 ← done1 + i
      let sink1 ← StringsInst.replace sink i3 x
      ok (cont (iter1, sink1))

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop 2:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.pour_strings_loop0_loop1
  {S : Type} (StringsInst : long.Strings S)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) (key : Array Std.U8 64#usize)
  (sink : S) (done1 : Std.Usize) (first_string : Std.Usize) :
  Result S
  := do
  loop
    (fun (iter1, sink1) => long.Reader.pour_strings_loop0_loop1.body
      StringsInst v key done1 first_string iter1 sink1)
    (iter, sink)

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop body 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.pour_strings_loop0.body
  {S : Type} (StringsInst : long.Strings S) (key : Array Std.U8 64#usize)
  (first_string : Std.Usize) (cipher : ext.Cipher)
  (v : alloc.vec.Vec (Array Std.U8 16#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 16#usize)) (sink : S) (done1 : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U8 16#usize)) × (alloc.vec.Vec
    (Array Std.U8 16#usize)) × S × Std.Usize) ((alloc.vec.Vec (Array Std.U8
    16#usize)) × (alloc.vec.Vec (Array Std.U8 16#usize)) × S))
  := do
  let s ← StringsInst.refused sink
  let i := Slice.len s
  if done1 < i
  then
    let s1 ← StringsInst.refused sink
    let i1 := Slice.len s1
    let i2 ← i1 - done1
    let here ←
      if i2 < long.SIDE
      then
        do
        let s2 ← StringsInst.refused sink
        let i3 := Slice.len s2
        i3 - done1
      else ok long.SIDE
    let v2 ←
      long.Reader.pour_strings_loop0_loop0 StringsInst
        { start := 0#usize, «end» := here } v sink done1 first_string
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
        Std.U8 16#usize)) v2 { «end» := here }
    let (s3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        (Array Std.U8 16#usize)) v1 { «end» := here }
    let s4 ← ext.Cipher.encrypt cipher s2 s3
    let v3 := index_mut_back s4
    let sink1 ←
      long.Reader.pour_strings_loop0_loop1 StringsInst
        { start := 0#usize, «end» := here } v3 key sink done1 first_string
    let done2 ← done1 + here
    ok (cont (v2, v3, sink1, done2))
  else ok (done (v, v1, sink))

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.pour_strings_loop0
  {S : Type} (StringsInst : long.Strings S)
  (v : alloc.vec.Vec (Array Std.U8 16#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 16#usize)) (key : Array Std.U8 64#usize)
  (sink : S) (done1 : Std.Usize) (first_string : Std.Usize)
  (cipher : ext.Cipher) :
  Result ((alloc.vec.Vec (Array Std.U8 16#usize)) × (alloc.vec.Vec (Array
    Std.U8 16#usize)) × S)
  := do
  loop
    (fun (v2, v3, sink1, done2) => long.Reader.pour_strings_loop0.body
      StringsInst key first_string cipher v2 v3 sink1 done2)
    (v, v1, sink, done1)

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop body 4:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.pour_strings_loop1_loop0.body
  {S : Type} (StringsInst : long.Strings S) (sink : S) (done1 : Std.Usize)
  (first_string : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (numbers : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some l =>
    let s ← StringsInst.refused sink
    let i ← done1 + l
    let i1 ← Slice.index_usize s i
    let i2 ← first_string + i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let a ← Array.update numbers l i3
    ok (cont (iter1, a))

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop 4:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.pour_strings_loop1_loop0
  {S : Type} (StringsInst : long.Strings S)
  (iter : core.ops.range.Range Std.Usize) (sink : S) (done1 : Std.Usize)
  (first_string : Std.Usize) (numbers : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, numbers1) => long.Reader.pour_strings_loop1_loop0.body
      StringsInst sink done1 first_string iter1 numbers1)
    (iter, numbers)

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop body 5:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.pour_strings_loop1_loop1.body
  {S : Type} (StringsInst : long.Strings S) (self : long.Reader)
  (done1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sink : S) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × S) (long.Reader × S))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sink))
  | some l =>
    let i ← 16#usize * long.PAGE
    let i1 ← i * l
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) self.pages { start := i1 }
    let page ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := 128#usize }
    let i2 ← done1 + l
    let b ← StringsInst.SHORT
    let o1 ← long.first_good page b
    let i3 ← lift (core.option.Option.unwrap_or o1 0#u32)
    let sink1 ← StringsInst.replace sink i2 i3
    ok (cont (iter1, sink1))

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop 5:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.pour_strings_loop1_loop1
  {S : Type} (StringsInst : long.Strings S)
  (iter : core.ops.range.Range Std.Usize) (self : long.Reader) (sink : S)
  (done1 : Std.Usize) :
  Result (long.Reader × S)
  := do
  loop
    (fun (iter1, sink1) => long.Reader.pour_strings_loop1_loop1.body
      StringsInst self done1 iter1 sink1)
    (iter, sink)

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop body 3:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.Reader.pour_strings_loop1.body
  {S : Type} (StringsInst : long.Strings S) (key : Array Std.U8 64#usize)
  (first_string : Std.Usize) (self : long.Reader) (sink : S)
  (done1 : Std.Usize) :
  Result (ControlFlow (long.Reader × S × Std.Usize) (long.Reader × S))
  := do
  let s ← StringsInst.refused sink
  let i := Slice.len s
  if done1 < i
  then
    let s1 ← StringsInst.refused sink
    let i1 := Slice.len s1
    let i2 ← i1 - done1
    let here ←
      if i2 < lanes.LANES
      then
        do
        let s2 ← StringsInst.refused sink
        let i3 := Slice.len s2
        i3 - done1
      else ok lanes.LANES
    let numbers := Array.repeat 4#usize 0#u64
    let numbers1 ←
      long.Reader.pour_strings_loop1_loop0 StringsInst
        { start := 0#usize, «end» := here } sink done1 first_string numbers
    let b ← StringsInst.SHORT
    let i3 ← lift (UScalar.cast_fromBool .U64 b)
    let i4 ← 1#u64 + i3
    let self1 ← long.Reader.turn self key numbers1 i4 1#usize
    let (self2, sink1) ←
      long.Reader.pour_strings_loop1_loop1 StringsInst
        { start := 0#usize, «end» := here } self1 sink done1
    let done2 ← done1 + here
    ok (cont (self2, sink1, done2))
  else ok (done (self, sink))

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]: loop 3:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.Reader.pour_strings_loop1
  {S : Type} (StringsInst : long.Strings S) (self : long.Reader)
  (key : Array Std.U8 64#usize) (sink : S) (done1 : Std.Usize)
  (first_string : Std.Usize) :
  Result (long.Reader × S)
  := do
  loop
    (fun (self1, sink1, done2) => long.Reader.pour_strings_loop1.body
      StringsInst key first_string self1 sink1 done2)
    (self, sink, done1)

/-- [seed_engine::long::{seed_engine::long::Reader}::pour_strings]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.Reader.pour_strings
  {S : Type} (StringsInst : long.Strings S) (self : long.Reader)
  (key : Array Std.U8 64#usize) (first : Std.Usize) (count : Std.Usize)
  (sink : S) :
  Result (long.Reader × S)
  := do
  let b ← StringsInst.SHORT
  let i ← if b
          then ok 12#usize
          else ok 4#usize
  let first_string ← first * i
  let b1 ← keys.Long.Insts.CoreCmpPartialEqLong.eq self.long keys.Long.Aes
  if b1
  then
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) key
        { «end» := 32#usize }
    let cipher ← ext.Cipher.new s
    let i1 ← lift (UScalar.cast .U64 first)
    let sink1 ← ext.Cipher.pour StringsInst.extSinkInst cipher i1 count sink
    let (v, v1, sink2) ←
      long.Reader.pour_strings_loop0 StringsInst self.numbers self.blocks key
        sink1 0#usize first_string cipher
    ok ({ self with numbers := v, blocks := v1 }, sink2)
  else
    let (self1, sink1) ←
      long.Reader.pour StringsInst.extSinkInst self key first count sink
    long.Reader.pour_strings_loop1 StringsInst self1 key sink1 0#usize
      first_string

/-- [seed_engine::long::first_wide]: loop body 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop_body]
def _root_.seed_engine.long.first_wide_loop.body
  (bytes : Slice Std.U8) (room : Std.U64) (out : Std.U64) (i : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  let i1 := Slice.len bytes
  let i2 ← i1 / 8#usize
  if i < i2
  then
    let x ← lanes.word bytes i
    let i3 ← i + 1#usize
    let b ← ct.open core.core.marker.CopyBool (x < room)
    if b
    then let i4 := Slice.len bytes
         ok (cont (x, i4))
    else ok (cont (out, i3))
  else ok (done out)

/-- [seed_engine::long::first_wide]: loop 0:
    Source: 'seed-engine/src/long.rs' -/
@[rust_loop]
def _root_.seed_engine.long.first_wide_loop
  (bytes : Slice Std.U8) (room : Std.U64) (out : Std.U64) (i : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (out1, i1) => long.first_wide_loop.body bytes room out1 i1)
    (out, i)

/-- [seed_engine::long::first_wide]:
    Source: 'seed-engine/src/long.rs' -/
@[reducible]
def _root_.seed_engine.long.first_wide
  (bytes : Slice Std.U8) (room : Std.U64) : Result Std.U64 := do
  long.first_wide_loop bytes room 0#u64 0#usize

/-- [seed_engine::long::spare_under]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.spare_under
  (long1 : keys.Long) (key : Array Std.U8 64#usize) («at» : Std.Usize)
  (room : Std.U64) :
  Result Std.U64
  := do
  let a := Array.repeat 16#usize 0#u8
  let held := Array.repeat 8#usize a
  let held1 ← long.spares long1 key «at» false held
  let s ← lift (Array.to_slice held1)
  let s1 ← core.slice.SliceArray.as_flattened s
  let out ← long.first_wide s1 room
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) held1
  ok out

/-- [seed_engine::long::spare_wide]:
    Source: 'seed-engine/src/long.rs' -/
def _root_.seed_engine.long.spare_wide
  (long1 : keys.Long) (key : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result Std.U64
  := do
  let i ← prime.ROOM
  long.spare_under long1 key «at» i

end seed_engine
