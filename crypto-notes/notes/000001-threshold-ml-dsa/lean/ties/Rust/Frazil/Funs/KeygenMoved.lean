-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.AllocSrcVecMod
import Rust.Frazil.Funs.Draw
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.Sources
import Rust.Frazil.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::keygen::moved::SIDE]
    Source: 'frazil/src/keygen/moved.rs' -/
@[global_simps, irreducible] def _root_.frazil.keygen.moved.SIDE : Std.Usize := 8#usize

/-- [frazil::keygen::moved::TILE]
    Source: 'frazil/src/keygen/moved.rs' -/
@[global_simps, irreducible] def _root_.frazil.keygen.moved.TILE : Std.Usize := 256#usize

/-- [frazil::keygen::moved::MOST]
    Source: 'frazil/src/keygen/moved.rs' -/
@[global_simps, irreducible]
def _root_.frazil.keygen.moved.MOST : Result Std.Usize := 1#usize <<< 12#i32

/-- [frazil::keygen::moved::SPAN]
    Source: 'frazil/src/keygen/moved.rs' -/
@[global_simps, irreducible]
def _root_.frazil.keygen.moved.SPAN : Result Std.Usize := keygen.moved.MOST

/-- [frazil::keygen::moved::_]
    Source: 'frazil/src/keygen/moved.rs' -/
@[global_simps, irreducible]
def _root_.frazil.keygen.moved._ : Result Unit := do
  let i ← keygen.moved.MOST
  let b ← core.num.Usize.is_multiple_of i keygen.moved.SIDE
  massert b
  let i1 ← keygen.moved.MOST
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← core.num.U64.MAX >>> 51#i32
  massert (i2 <= i3)

/-- [frazil::keygen::moved::{impl core::ops::drop::Drop for frazil::keygen::moved::Masks}::drop]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.Masks.Insts.CoreOpsDropDrop.drop
  (self : keygen.moved.Masks) : Result keygen.moved.Masks := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.large
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.long
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.ring
  ok { large := v, long := v1, ring := v2 }

/-- Trait implementation: [frazil::keygen::moved::{impl core::ops::drop::Drop for frazil::keygen::moved::Masks}]
    Source: 'frazil/src/keygen/moved.rs' -/
@[reducible]
def _root_.frazil.keygen.moved.Masks.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keygen.moved.Masks := {
  drop := keygen.moved.Masks.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::keygen::moved::add_wide]: loop body 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.add_wide_loop0_loop0.body
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let a ← Array.index_usize x k
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Array.index_usize w k
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i2 i4)
    let sum1 ← lift (core.num.U64.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [frazil::keygen::moved::add_wide]: loop 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.add_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize)
  (i : Std.Usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => keygen.moved.add_wide_loop0_loop0.body x w i iter1
      sum1)
    (iter, sum)

/-- [frazil::keygen::moved::add_wide]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.add_wide_loop0.body
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let sum ← Slice.index_usize sums i
    let sum1 ←
      keygen.moved.add_wide_loop0_loop0
        { start := 0#usize, «end» := keygen.moved.SIDE } x w i sum
    let s ← Slice.update sums i sum1
    ok (cont (iter1, s))

/-- [frazil::keygen::moved::add_wide]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.add_wide_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize)
  (sums : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => keygen.moved.add_wide_loop0.body x w iter1 sums1)
    (iter, sums)

/-- [frazil::keygen::moved::add_wide]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.add_wide
  (sums : Slice Std.U64) («at» : Std.Usize)
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize) :
  Result (Slice Std.U64)
  := do
  let i ← «at» + keygen.moved.TILE
  let (sums1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) sums
      { start := «at», «end» := i }
  let sums2 ←
    keygen.moved.add_wide_loop0
      { start := 0#usize, «end» := keygen.moved.TILE } x w sums1
  ok (index_mut_back sums2)

/-- [frazil::keygen::moved::add_narrow]: loop body 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.add_narrow_loop0_loop0.body
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let a ← Array.index_usize x k
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize w k
    let i3 ← lift (core.num.U32.wrapping_mul i1 i2)
    let sum1 ← lift (core.num.U32.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [frazil::keygen::moved::add_narrow]: loop 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.add_narrow_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize)
  (i : Std.Usize) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => keygen.moved.add_narrow_loop0_loop0.body x w i iter1
      sum1)
    (iter, sum)

/-- [frazil::keygen::moved::add_narrow]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.add_narrow_loop0.body
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let sum ← Slice.index_usize sums i
    let sum1 ←
      keygen.moved.add_narrow_loop0_loop0
        { start := 0#usize, «end» := keygen.moved.SIDE } x w i sum
    let s ← Slice.update sums i sum1
    ok (cont (iter1, s))

/-- [frazil::keygen::moved::add_narrow]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.add_narrow_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize)
  (sums : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1) => keygen.moved.add_narrow_loop0.body x w iter1 sums1)
    (iter, sums)

/-- [frazil::keygen::moved::add_narrow]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.add_narrow
  (sums : Slice Std.U32) («at» : Std.Usize)
  (x : Array (Array Std.U32 256#usize) 8#usize) (w : Array Std.U32 8#usize) :
  Result (Slice Std.U32)
  := do
  let i ← «at» + keygen.moved.TILE
  let (sums1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) sums
      { start := «at», «end» := i }
  let sums2 ←
    keygen.moved.add_narrow_loop0
      { start := 0#usize, «end» := keygen.moved.TILE } x w sums1
  ok (index_mut_back sums2)

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::new]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.Weights.new_loop0.body
  (keys : seed_engine.keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (q : alloc.vec.Vec sources.OverQ) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sources.OverQ)) (alloc.vec.Vec sources.OverQ))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some s =>
    let oq ← sources.OverQ.new keys s
    let q1 ← alloc.vec.Vec.push q oq
    ok (cont (iter1, q1))

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::new]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.Weights.new_loop0
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (q : alloc.vec.Vec sources.OverQ) :
  Result (alloc.vec.Vec sources.OverQ)
  := do
  loop
    (fun (iter1, q1) => keygen.moved.Weights.new_loop0.body keys iter1 q1)
    (iter, q)

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::new]: loop body 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.Weights.new_loop1.body
  (keys : seed_engine.keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (ring : alloc.vec.Vec draw.OverRing) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.OverRing)) (alloc.vec.Vec draw.OverRing))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ring)
  | some s =>
    let or ← draw.OverRing.new keys s
    let ring1 ← alloc.vec.Vec.push ring or
    ok (cont (iter1, ring1))

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::new]: loop 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.Weights.new_loop1
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (ring : alloc.vec.Vec draw.OverRing) :
  Result (alloc.vec.Vec draw.OverRing)
  := do
  loop
    (fun (iter1, ring1) => keygen.moved.Weights.new_loop1.body keys iter1
      ring1)
    (iter, ring)

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::new]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.Weights.new
  (p : profile.Profile) (keys : seed_engine.keys.Keys) :
  Result keygen.moved.Weights
  := do
  let b ← profile.Profile.fixed p
  let i ←
    if b
    then ok 1#usize
    else do
         let i1 ← profile.Profile.lanes p
         1#usize + i1
  let q ←
    keygen.moved.Weights.new_loop0 { start := 0#usize, «end» := i } keys
      (alloc.vec.Vec.new sources.OverQ)
  let ring ←
    keygen.moved.Weights.new_loop1 { start := 0#usize, «end» := p.slots } keys
      (alloc.vec.Vec.new draw.OverRing)
  let op ← sources.OverP.new keys
  let s ← profile.Profile.small p
  ok { p := op, q, ring, m := s.m }

/-- [frazil::keygen::moved::put_planes]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.put_planes_loop.body
  (weight : Array Std.U32 8#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    8#usize))) (Slice (Array Std.U32 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some c =>
    let i ← Array.index_usize weight c
    let (a, index_mut_back) ← Slice.index_mut_usize w c
    let a1 ← Array.update a k i
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [frazil::keygen::moved::put_planes]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.put_planes_loop
  (iter : core.ops.range.Range Std.Usize) (weight : Array Std.U32 8#usize)
  (k : Std.Usize) (w : Slice (Array Std.U32 8#usize)) :
  Result (Slice (Array Std.U32 8#usize))
  := do
  loop
    (fun (iter1, w1) => keygen.moved.put_planes_loop.body weight k iter1 w1)
    (iter, w)

/-- [frazil::keygen::moved::put_planes]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.put_planes
  (weight : Array Std.U32 8#usize) (k : Std.Usize)
  (w : Slice (Array Std.U32 8#usize)) :
  Result (Slice (Array Std.U32 8#usize))
  := do
  let i := Slice.len w
  keygen.moved.put_planes_loop { start := 0#usize, «end» := i } weight k w

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::put]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.Weights.put_loop0.body
  (v : alloc.vec.Vec sources.OverQ) (set : Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    8#usize))) (Slice (Array Std.U32 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some s =>
    let oq ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sources.OverQ)
        v s
    let i ← sources.OverQ.of oq set
    let i1 ← 2#usize + s
    let (a, index_mut_back) ← Slice.index_mut_usize w i1
    let a1 ← Array.update a k i
    let s1 := index_mut_back a1
    ok (cont (iter1, s1))

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::put]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.Weights.put_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sources.OverQ)
  (set : Std.U32) (k : Std.Usize) (w : Slice (Array Std.U32 8#usize)) :
  Result (Slice (Array Std.U32 8#usize))
  := do
  loop
    (fun (iter1, w1) => keygen.moved.Weights.put_loop0.body v set k iter1 w1)
    (iter, w)

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::put]: loop body 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.Weights.put_loop1.body
  (v : alloc.vec.Vec sources.OverQ) (v1 : alloc.vec.Vec draw.OverRing)
  (i : Std.Usize) (set : Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    8#usize))) (Slice (Array Std.U32 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some s =>
    let or ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.OverRing)
        v1 s
    let a ← draw.OverRing.of or set
    let i1 := alloc.vec.Vec.len v
    let i2 ← 2#usize + i1
    let i3 ← i * s
    let i4 ← i2 + i3
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.U32
        8#usize)) w { start := i4 }
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U32 8#usize))
        s1 { «end» := i }
    let s3 ← keygen.moved.put_planes a k s2
    let s4 := index_mut_back1 s3
    let w1 := index_mut_back s4
    ok (cont (iter1, w1))

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::put]: loop 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.Weights.put_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sources.OverQ)
  (v1 : alloc.vec.Vec draw.OverRing) (i : Std.Usize) (set : Std.U32)
  (k : Std.Usize) (w : Slice (Array Std.U32 8#usize)) :
  Result (Slice (Array Std.U32 8#usize))
  := do
  loop
    (fun (iter1, w1) => keygen.moved.Weights.put_loop1.body v v1 i set k iter1
      w1)
    (iter, w)

/-- [frazil::keygen::moved::{frazil::keygen::moved::Weights}::put]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.Weights.put
  (self : keygen.moved.Weights) (set : Std.U32) (k : Std.Usize)
  (w : Slice (Array Std.U32 8#usize)) :
  Result (Slice (Array Std.U32 8#usize))
  := do
  let weight ← sources.OverP.of self.p set
  let i ← lift (UScalar.cast .U32 weight)
  let (a, index_mut_back) ← Slice.index_mut_usize w 0#usize
  let i1 ← lift (i &&& 33554431#u32)
  let a1 ← Array.update a k i1
  let i2 ← weight >>> 25#i32
  let w1 := index_mut_back a1
  let (a2, index_mut_back1) ← Slice.index_mut_usize w1 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let a3 ← Array.update a2 k i3
  let i4 := alloc.vec.Vec.len self.q
  let s := index_mut_back1 a3
  let w2 ←
    keygen.moved.Weights.put_loop0 { start := 0#usize, «end» := i4 } 
      self.q set k s
  let i5 := alloc.vec.Vec.len self.ring
  keygen.moved.Weights.put_loop1 { start := 0#usize, «end» := i5 } self.q
    self.ring self.m set k w2

/-- [frazil::keygen::moved::cut]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.cut_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize words i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← 2#usize * i
    let i4 ← lift (i2 &&& 67108863#u32)
    let x1 ← Array.update x i3 i4
    let i5 ← Slice.index_usize words i
    let i6 ← i5 >>> 32#i32
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← 2#usize * i
    let i9 ← i8 + 1#usize
    let i10 ← lift (i7 &&& 67108863#u32)
    let a ← Array.update x1 i9 i10
    ok (cont (iter1, a))

/-- [frazil::keygen::moved::cut]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.cut_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (x : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, x1) => keygen.moved.cut_loop.body words iter1 x1)
    (iter, x)

/-- [frazil::keygen::moved::cut]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.cut
  (words : Slice Std.U64) (x : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let i ← keygen.moved.TILE / 2#usize
  keygen.moved.cut_loop { start := 0#usize, «end» := i } words x

/-- [frazil::keygen::moved::lay]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.lay_loop.body
  (words : Slice Std.U64) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array (Array Std.U32 256#usize) 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array (Array
    Std.U32 256#usize) 8#usize))) (Slice (Array (Array Std.U32 256#usize)
    8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let i ← keygen.moved.TILE / 2#usize
    let i1 ← i * t
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) words
        { start := i1 }
    let (a, index_mut_back) ← Slice.index_mut_usize x t
    let (a1, index_mut_back1) ← Array.index_mut_usize a k
    let a2 ← keygen.moved.cut s a1
    let a3 := index_mut_back1 a2
    let s1 := index_mut_back a3
    ok (cont (iter1, s1))

/-- [frazil::keygen::moved::lay]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.lay_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (k : Std.Usize) (x : Slice (Array (Array Std.U32 256#usize) 8#usize)) :
  Result (Slice (Array (Array Std.U32 256#usize) 8#usize))
  := do
  loop
    (fun (iter1, x1) => keygen.moved.lay_loop.body words k iter1 x1)
    (iter, x)

/-- [frazil::keygen::moved::lay]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.lay
  (words : Slice Std.U64) (k : Std.Usize)
  (x : Slice (Array (Array Std.U32 256#usize) 8#usize)) :
  Result (Slice (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let i ← profile.BOTH / keygen.moved.TILE
  keygen.moved.lay_loop { start := 0#usize, «end» := i } words k x

/-- [frazil::keygen::moved::{frazil::keygen::moved::Sums}::read]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.Sums.read_loop.body
  («over» : keygen.moved.Weights) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U32 256#usize)
  8#usize))) (v : alloc.vec.Vec (Array Std.U32 8#usize))
  (pieces : seed_engine.pieces.Pieces) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing (alloc.vec.Vec (Array (Array
    Std.U32 256#usize) 8#usize))) × (alloc.vec.Vec (Array Std.U32 8#usize)) ×
    seed_engine.pieces.Pieces) ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U32 256#usize)
    8#usize))) × (alloc.vec.Vec (Array Std.U32 8#usize)) ×
    seed_engine.pieces.Pieces))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, z1, v, pieces))
  | some k =>
    let s ← seed_engine.pieces.Pieces.impl.sets pieces
    let i ← first + k
    let set ← Slice.index_usize s i
    let i1 ← first + k
    let i2 ← profile.BOTH / 4#usize
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ (0#usize, i2) ]))
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let (pieces1, v2) ← seed_engine.pieces.Pieces.read pieces i1 s1 v1
    let z2 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z2
    let s2 := alloc.vec.Vec.deref v3
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 8#usize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)))) z1
    let (s3, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v4)
    let s4 ← keygen.moved.lay s2 k s3
    let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v)
    let s6 ← keygen.moved.Weights.put «over» set k s5
    let v5 := deref_mut_back3 s6
    let v6 := deref_mut_back2 s4
    let z3 := deref_mut_back1 v6
    ok (cont (iter1, z2, z3, v5, pieces1))

/-- [frazil::keygen::moved::{frazil::keygen::moved::Sums}::read]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.Sums.read_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U32 256#usize)
  8#usize))) (v : alloc.vec.Vec (Array Std.U32 8#usize))
  (pieces : seed_engine.pieces.Pieces) («over» : keygen.moved.Weights)
  (first : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array (Array Std.U32 256#usize) 8#usize))) × (alloc.vec.Vec
    (Array Std.U32 8#usize)) × seed_engine.pieces.Pieces)
  := do
  loop
    (fun (iter1, z2, z3, v1, pieces1) => keygen.moved.Sums.read_loop.body «over»
      first iter1 z2 z3 v1 pieces1)
    (iter, z, z1, v, pieces)

/-- [frazil::keygen::moved::{frazil::keygen::moved::Sums}::read]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.Sums.read
  (self : keygen.moved.Sums) (pieces : seed_engine.pieces.Pieces)
  («over» : keygen.moved.Weights) (first : Std.Usize) :
  Result (keygen.moved.Sums × seed_engine.pieces.Pieces)
  := do
  let s ← seed_engine.pieces.Pieces.impl.sets pieces
  let i := Slice.len s
  let left ← i - first
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.w)
  let a := Array.repeat 8#usize 0#u32
  let s2 ←
    core.slice.Slice.fill (core.clone.CloneArray 8#usize core.clone.CloneU32)
      s1 a
  let (v, i1) ←
    if left < keygen.moved.SIDE
    then let v1 := deref_mut_back s2
         ok (v1, left)
    else let v1 := deref_mut_back s2
         ok (v1, keygen.moved.SIDE)
  let (z, z1, v1, pieces1) ←
    keygen.moved.Sums.read_loop { start := 0#usize, «end» := i1 } self.words
      self.x v pieces «over» first
  ok ({ self with words := z, x := z1, w := v1 }, pieces1)

/-- [frazil::keygen::moved::add_planes]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.add_planes_loop.body
  («at» : Std.Usize) (x : Array (Array Std.U32 256#usize) 8#usize)
  (w : Slice (Array Std.U32 8#usize)) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some v =>
    let i ← profile.BOTH * v
    let i1 ← i + «at»
    let a ← Slice.index_usize w v
    let sums1 ← keygen.moved.add_narrow sums i1 x a
    ok (cont (iter1, sums1))

/-- [frazil::keygen::moved::add_planes]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.add_planes_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32)
  («at» : Std.Usize) (x : Array (Array Std.U32 256#usize) 8#usize)
  (w : Slice (Array Std.U32 8#usize)) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1) => keygen.moved.add_planes_loop.body «at» x w iter1
      sums1)
    (iter, sums)

/-- [frazil::keygen::moved::add_planes]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.add_planes
  (sums : Slice Std.U32) («at» : Std.Usize)
  (x : Array (Array Std.U32 256#usize) 8#usize)
  (w : Slice (Array Std.U32 8#usize)) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len w
  keygen.moved.add_planes_loop { start := 0#usize, «end» := i } sums «at» x w

/-- [frazil::keygen::moved::add_rows]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.add_rows_loop.body
  («at» : Std.Usize) (x : Array (Array Std.U32 256#usize) 8#usize)
  (w : Slice (Array Std.U32 8#usize)) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some v =>
    let i ← profile.BOTH * v
    let i1 ← i + «at»
    let a ← Slice.index_usize w v
    let sums1 ← keygen.moved.add_wide sums i1 x a
    ok (cont (iter1, sums1))

/-- [frazil::keygen::moved::add_rows]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.add_rows_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  («at» : Std.Usize) (x : Array (Array Std.U32 256#usize) 8#usize)
  (w : Slice (Array Std.U32 8#usize)) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => keygen.moved.add_rows_loop.body «at» x w iter1
      sums1)
    (iter, sums)

/-- [frazil::keygen::moved::add_rows]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.add_rows
  (sums : Slice Std.U64) («at» : Std.Usize)
  (x : Array (Array Std.U32 256#usize) 8#usize)
  (w : Slice (Array Std.U32 8#usize)) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len w
  keygen.moved.add_rows_loop { start := 0#usize, «end» := i } sums «at» x w

/-- [frazil::keygen::moved::{frazil::keygen::moved::Sums}::add]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.Sums.add_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U32 256#usize)
  8#usize))) (v : alloc.vec.Vec (Array Std.U32 8#usize)) (wide : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
    ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z1, z2))
  | some t =>
    let i ← keygen.moved.TILE * t
    let i1 ← Array.index_usize profile.PLACES 0#usize
    let rows ← if i < i1
               then ok wide
               else ok 3#usize
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z1
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i2 ← keygen.moved.TILE * t
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 8#usize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)))) z
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 256#usize) 8#usize)) v2 t
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
        Std.U32 8#usize)) v { «end» := rows }
    let s2 ← keygen.moved.add_rows s i2 a s1
    let (v3, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z2
    let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
    let i3 ← keygen.moved.TILE * t
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 8#usize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)))) z
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 256#usize) 8#usize)) v4 t
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (Array Std.U32 8#usize)) v { start := wide }
    let s5 ← keygen.moved.add_planes s3 i3 a1 s4
    let v5 := deref_mut_back3 s5
    let z3 := deref_mut_back2 v5
    let v6 := deref_mut_back1 s2
    let z4 := deref_mut_back v6
    ok (cont (iter1, z4, z3))

/-- [frazil::keygen::moved::{frazil::keygen::moved::Sums}::add]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.Sums.add_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U32 256#usize)
  8#usize))) (v : alloc.vec.Vec (Array Std.U32 8#usize))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (wide : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, z3, z4) => keygen.moved.Sums.add_loop.body z v wide iter1 z3
      z4)
    (iter, z1, z2)

/-- [frazil::keygen::moved::{frazil::keygen::moved::Sums}::add]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.Sums.add
  (self : keygen.moved.Sums) : Result keygen.moved.Sums := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.wide
  let i := alloc.vec.Vec.len v
  let wide ← i / profile.BOTH
  let i1 ← profile.BOTH / keygen.moved.TILE
  let (z, z1) ←
    keygen.moved.Sums.add_loop { start := 0#usize, «end» := i1 } self.x 
      self.w self.wide self.narrow wide
  ok { self with wide := z, narrow := z1 }

/-- [frazil::keygen::moved::fold_long]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.fold_long_loop.body
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← seed_engine.fq.reduce_word i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let s ← Slice.update sums i i3
    ok (cont (iter1, s))

/-- [frazil::keygen::moved::fold_long]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.fold_long_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => keygen.moved.fold_long_loop.body iter1 sums1)
    (iter, sums)

/-- [frazil::keygen::moved::fold_long]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.fold_long
  (sums : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len sums
  keygen.moved.fold_long_loop { start := 0#usize, «end» := i } sums

/-- [frazil::keygen::moved::fold_large]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.fold_large_loop.body
  (iter : core.ops.range.Range Std.Usize) (wide : Slice Std.U64)
  (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wide, sums))
  | some i =>
    let i1 ← profile.BOTH + i
    let i2 ← Slice.index_usize wide i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← i3 <<< 25#i32
    let i5 ← Slice.index_usize wide i
    let i6 ← lift (UScalar.cast .U128 i5)
    let both ← lift (core.num.U128.wrapping_add i4 i6)
    let i7 ← Slice.index_usize sums i
    let i8 ← seed_engine.large.reduce both
    let i9 ← seed_engine.large.add i7 i8
    let s ← Slice.update sums i i9
    let wide1 ← Slice.update wide i 0#u64
    let i10 ← profile.BOTH + i
    let s1 ← Slice.update wide1 i10 0#u64
    ok (cont (iter1, s1, s))

/-- [frazil::keygen::moved::fold_large]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.fold_large_loop
  (iter : core.ops.range.Range Std.Usize) (wide : Slice Std.U64)
  (sums : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, wide1, sums1) => keygen.moved.fold_large_loop.body iter1 wide1
      sums1)
    (iter, wide, sums)

/-- [frazil::keygen::moved::fold_large]:
    Source: 'frazil/src/keygen/moved.rs' -/
@[reducible]
def _root_.frazil.keygen.moved.fold_large
  (wide : Slice Std.U64) (sums : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  keygen.moved.fold_large_loop { start := 0#usize, «end» := profile.BOTH } wide
    sums

/-- [frazil::keygen::moved::{frazil::keygen::moved::Sums}::fold]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.Sums.fold
  (self : keygen.moved.Sums) : Result keygen.moved.Sums := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.wide
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let (s1, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut self.large)
  let (s2, s3) ← keygen.moved.fold_large s s1
  let v1 := deref_mut_back1 s2
  let z := deref_mut_back v1
  let (v2, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z
  let i ← 2#usize * profile.BOTH
  let (s4, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) v2 { start := i }
  let s5 ← keygen.moved.fold_long s4
  let v3 := index_mut_back s5
  let z1 := deref_mut_back3 v3
  let v4 := deref_mut_back2 s3
  ok { self with wide := z1, large := v4 }

/-- [frazil::keygen::moved::residues]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.residues_loop.body
  (sums : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i2 ← lift (UScalar.cast .U32 i1)
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [frazil::keygen::moved::residues]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.residues_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.moved.residues_loop.body sums iter1 out1)
    (iter, out)

/-- [frazil::keygen::moved::residues]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.residues
  (sums : Slice Std.U64) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len sums
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := alloc.vec.Vec.len out
  keygen.moved.residues_loop { start := 0#usize, «end» := i1 } sums out

/-- [frazil::keygen::moved::planes]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.planes_loop.body
  (sums : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let i2 ← lift (UScalar.cast .U64 i1)
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [frazil::keygen::moved::planes]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.planes_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => keygen.moved.planes_loop.body sums iter1 out1)
    (iter, out)

/-- [frazil::keygen::moved::planes]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.planes
  (sums : Slice Std.U32) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len sums
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := alloc.vec.Vec.len out
  keygen.moved.planes_loop { start := 0#usize, «end» := i1 } sums out

/-- [frazil::keygen::moved::draw]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.draw_loop0.body
  (op : sources.OverP) (v : alloc.vec.Vec sources.OverQ)
  (v1 : alloc.vec.Vec draw.OverRing) (i : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  (sums : keygen.moved.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.pieces.Pieces × keygen.moved.Sums) keygen.moved.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some first =>
    let i1 ← keygen.moved.SIDE * first
    let (sums1, pieces1) ←
      keygen.moved.Sums.read sums pieces
        { p := op, q := v, ring := v1, m := i } i1
    let sums2 ← keygen.moved.Sums.add sums1
    let i2 ← first + 1#usize
    let i3 ← keygen.moved.SIDE * i2
    let i4 ← keygen.moved.SPAN
    let b ← core.num.Usize.is_multiple_of i3 i4
    if b
    then
      let sums3 ← keygen.moved.Sums.fold sums2
      ok (cont (iter1, pieces1, sums3))
    else
      let i5 ← first + 1#usize
      let i6 ← keygen.moved.SIDE * i5
      if i6 >= count
      then
        let sums3 ← keygen.moved.Sums.fold sums2
        ok (cont (iter1, pieces1, sums3))
      else ok (cont (iter1, pieces1, sums2))

/-- [frazil::keygen::moved::draw]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.draw_loop0
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  (op : sources.OverP) (v : alloc.vec.Vec sources.OverQ)
  (v1 : alloc.vec.Vec draw.OverRing) (i : Std.Usize) (count : Std.Usize)
  (sums : keygen.moved.Sums) :
  Result keygen.moved.Sums
  := do
  loop
    (fun (iter1, pieces1, sums1) => keygen.moved.draw_loop0.body op v v1 i
      count iter1 pieces1 sums1)
    (iter, pieces, sums)

/-- [frazil::keygen::moved::draw]: loop body 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.draw_loop1.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← 2#usize + s
    let i1 ← profile.BOTH * i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) v1 { start := i1 }
    if s = 0#usize
    then
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
          { «end» := profile.BOTH }
      let v2 ← keygen.moved.residues s2
      let v3 ← alloc.vec.Vec.push v v2
      ok (cont (iter1, v3))
    else
      let i2 ← Array.index_usize profile.PLACES 0#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
          { «end» := i2 }
      let v2 ← keygen.moved.residues s2
      let v3 ← alloc.vec.Vec.push v v2
      ok (cont (iter1, v3))

/-- [frazil::keygen::moved::draw]: loop 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.draw_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v1) => keygen.moved.draw_loop1.body z iter1 v1)
    (iter, v)

/-- [frazil::keygen::moved::draw]: loop body 2:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.draw_loop2.body
  (i : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← i * profile.BOTH
    let i2 ← i1 * s
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v1 { start := i2 }
    let i3 ← i * profile.BOTH
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s1
        { «end» := i3 }
    let v2 ← keygen.moved.planes s2
    let v3 ← alloc.vec.Vec.push v v2
    ok (cont (iter1, v3))

/-- [frazil::keygen::moved::draw]: loop 2:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.draw_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1) => keygen.moved.draw_loop2.body i z iter1 v1)
    (iter, v)

/-- [frazil::keygen::moved::draw]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.draw
  (p : profile.Profile) (keys : seed_engine.keys.Keys)
  (rid : Array Std.U8 64#usize) :
  Result keygen.moved.Masks
  := do
  let s ← lift (Array.to_slice rid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil/move") s1
  let pieces ← seed_engine.pieces.Pieces.new keys a
  let «over» ← keygen.moved.Weights.new p keys
  let i := alloc.vec.Vec.len «over».q
  let wide ← 2#usize + i
  let narrow ← «over».m * p.slots
  let s2 ← seed_engine.pieces.Pieces.impl.sets pieces
  let count := Slice.len s2
  let i1 ← profile.BOTH / 2#usize
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let a1 := Array.repeat 256#usize 0#u32
  let a2 := Array.repeat 8#usize a1
  let i2 ← profile.BOTH / keygen.moved.TILE
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize (core.clone.CloneArray
      256#usize core.clone.CloneU32)) a2 i2
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 8#usize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))) v1
  let a3 := Array.repeat 8#usize 0#u32
  let i3 ← wide + narrow
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU32) a3
      i3
  let i4 ← wide * profile.BOTH
  let v3 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i4
  let z2 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v3
  let i5 ← narrow * profile.BOTH
  let v4 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i5
  let z3 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v4
  let v5 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 profile.BOTH
  let i6 ← core.num.Usize.div_ceil count keygen.moved.SIDE
  let sums ←
    keygen.moved.draw_loop0 { start := 0#usize, «end» := i6 } pieces 
      «over».p «over».q «over».ring «over».m count
      { words := z, x := z1, w := v2, wide := z2, narrow := z3, large := v5 }
  let (v6, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) sums.large
  let i7 := alloc.vec.Vec.len «over».q
  let v7 ←
    keygen.moved.draw_loop1 { start := 0#usize, «end» := i7 } sums.wide
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
  let v8 ←
    keygen.moved.draw_loop2 { start := 0#usize, «end» := p.slots } «over».m
      sums.narrow (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
  ok { large := v6, long := v7, ring := v8 }

/-- [frazil::keygen::moved::unwrapped]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.unwrapped (x : Std.U64) : Result Std.I64 := do
  let i ← seed_engine.large.P
  let i1 ← i - 4#u64
  if x >= i1
  then
    let i2 ← lift (UScalar.hcast .I64 x)
    let i3 ← seed_engine.large.P
    let i4 ← lift (UScalar.hcast .I64 i3)
    i2 - i4
  else ok (UScalar.hcast .I64 x)

/-- [frazil::keygen::moved::take_long]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.take_long_loop.body
  (opened : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (points : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let i1 ← Slice.index_usize opened i
    let i2 ← keygen.moved.unwrapped i1
    let i3 ← lift (UScalar.hcast .I64 mldsa.ring.Q)
    let i4 ← core.num.I64.rem_euclid i2 i3
    let i5 ← lift (IScalar.hcast .U32 i4)
    let i6 ← Slice.index_usize points i
    let i7 ← mldsa.ring.sub i5 i6
    let s ← Slice.update points i i7
    ok (cont (iter1, s))

/-- [frazil::keygen::moved::take_long]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.take_long_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (opened : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, points1) => keygen.moved.take_long_loop.body opened iter1
      points1)
    (iter, points)

/-- [frazil::keygen::moved::take_long]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.take_long
  (points : Slice Std.U32) (opened : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len points
  keygen.moved.take_long_loop { start := 0#usize, «end» := i } points opened

/-- [frazil::keygen::moved::take_ring]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.take_ring_loop0.body
  (opened : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some i =>
    let i1 ← Slice.index_usize planes i
    let i2 ← Slice.index_usize opened i
    let i3 ← keygen.moved.unwrapped i2
    let i4 ← lift (IScalar.hcast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_sub i1 i4)
    let s ← Slice.update planes i i5
    ok (cont (iter1, s))

/-- [frazil::keygen::moved::take_ring]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.take_ring_loop0
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (opened : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => keygen.moved.take_ring_loop0.body opened iter1
      planes1)
    (iter, planes)

/-- [frazil::keygen::moved::take_ring]: loop body 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.take_ring_loop1.body
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some i =>
    let i1 ← Slice.index_usize planes i
    let i2 ← core.num.U64.wrapping_neg i1
    let s ← Slice.update planes i i2
    ok (cont (iter1, s))

/-- [frazil::keygen::moved::take_ring]: loop 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.take_ring_loop1
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => keygen.moved.take_ring_loop1.body iter1 planes1)
    (iter, planes)

/-- [frazil::keygen::moved::take_ring]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.take_ring
  (planes : Slice Std.U64) (opened : Slice Std.U64) (bits : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let planes1 ←
    keygen.moved.take_ring_loop0 { start := 0#usize, «end» := profile.BOTH }
      planes opened
  let i := Slice.len planes1
  let planes2 ←
    keygen.moved.take_ring_loop1 { start := 0#usize, «end» := i } planes1
  seed_engine.lifts.cut planes2 bits

/-- [frazil::keygen::moved::{frazil::keygen::moved::Masks}::take_from]: loop body 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.Masks.take_from_loop0.body
  (opened : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) v s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let s2 ← keygen.moved.take_long s1 opened
    let v2 := deref_mut_back s2
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [frazil::keygen::moved::{frazil::keygen::moved::Masks}::take_from]: loop 0:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.Masks.take_from_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (opened : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v1) => keygen.moved.Masks.take_from_loop0.body opened iter1
      v1)
    (iter, v)

/-- [frazil::keygen::moved::{frazil::keygen::moved::Masks}::take_from]: loop body 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.moved.Masks.take_from_loop1.body
  (p : profile.Profile) (opened : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let i ← profile.Profile.held p
    let s2 ← keygen.moved.take_ring s1 opened i
    let v2 := deref_mut_back s2
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [frazil::keygen::moved::{frazil::keygen::moved::Masks}::take_from]: loop 1:
    Source: 'frazil/src/keygen/moved.rs' -/
@[rust_loop]
def _root_.frazil.keygen.moved.Masks.take_from_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (p : profile.Profile)
  (opened : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1) => keygen.moved.Masks.take_from_loop1.body p opened iter1
      v1)
    (iter, v)

/-- [frazil::keygen::moved::{frazil::keygen::moved::Masks}::take_from]:
    Source: 'frazil/src/keygen/moved.rs' -/
def _root_.frazil.keygen.moved.Masks.take_from
  (self : keygen.moved.Masks) (p : profile.Profile) (opened : Slice Std.U64) :
  Result keygen.moved.Masks
  := do
  let i := alloc.vec.Vec.len self.long
  let v ←
    keygen.moved.Masks.take_from_loop0 { start := 0#usize, «end» := i }
      self.long opened
  let i1 := alloc.vec.Vec.len self.ring
  let v1 ←
    keygen.moved.Masks.take_from_loop1 { start := 0#usize, «end» := i1 }
      self.ring p opened
  ok { self with long := v, ring := v1 }

end frazil
