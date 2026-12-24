-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRun.Types
import Rust.FrazilRun.Funs.Keygen
import Rust.FrazilRun.Funs.Profile
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : frazil.Ext]

/-- [frazil::fixed::add_bits]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.add_bits_loop.body
  (bits : Std.U128) (weight : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (planes : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← weight >>> c
    let i1 ← lift (i &&& 1#u8)
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← lift (core.num.U128.wrapping_sub 0#u128 i2)
    let i4 ← lift (bits &&& i3)
    let i5 ← Array.index_usize planes c
    let i6 ← lift (i5 ^^^ i4)
    let a ← Array.update planes c i6
    ok (cont (iter1, a))

/-- [frazil::fixed::add_bits]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.add_bits_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U128 8#usize)
  (bits : Std.U128) (weight : Std.U8) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, planes1) => fixed.add_bits_loop.body bits weight iter1
      planes1)
    (iter, planes)

/-- [frazil::fixed::add_bits]:
    Source: 'frazil/src/fixed.rs' -/
@[reducible]
def _root_.frazil.fixed.add_bits
  (planes : Array Std.U128 8#usize) (bits : Std.U128) (weight : Std.U8) :
  Result (Array Std.U128 8#usize)
  := do
  fixed.add_bits_loop { start := 0#usize, «end» := 8#usize } planes bits weight

/-- [frazil::fixed::add_kits]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.add_kits_loop.body
  («over» : Slice sources.OverE) (set : Std.U32) (signed : Std.U32)
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array (Array Std.U128 8#usize) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array (Array
    Std.U128 8#usize) 2#usize))) (Slice (Array (Array Std.U128 8#usize)
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let i ← 2#usize * y
    let i1 ← Slice.index_usize words i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← 2#usize * y
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize words i4
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← i6 <<< 64#i32
    let bits ← lift (i2 ||| i7)
    let (a, index_mut_back) ← Slice.index_mut_usize out y
    let (a1, index_mut_back1) ← Array.index_mut_usize a 0#usize
    let i8 := Slice.len «over»
    let i9 ← y % i8
    let oe ← Slice.index_usize «over» i9
    let i10 ← sources.OverE.of oe set
    let a2 ← fixed.add_bits a1 bits i10
    let a3 := index_mut_back1 a2
    let out1 := index_mut_back a3
    let (a4, index_mut_back2) ← Slice.index_mut_usize out1 y
    let (a5, index_mut_back3) ← Array.index_mut_usize a4 1#usize
    let i11 := Slice.len «over»
    let i12 ← y % i11
    let oe1 ← Slice.index_usize «over» i12
    let i13 ← sources.OverE.of oe1 signed
    let a6 ← fixed.add_bits a5 bits i13
    let a7 := index_mut_back3 a6
    let s := index_mut_back2 a7
    ok (cont (iter1, s))

/-- [frazil::fixed::add_kits]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.add_kits_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array (Array Std.U128 8#usize) 2#usize))
  («over» : Slice sources.OverE) (set : Std.U32) (signed : Std.U32)
  (words : Slice Std.U64) :
  Result (Slice (Array (Array Std.U128 8#usize) 2#usize))
  := do
  loop
    (fun (iter1, out1) => fixed.add_kits_loop.body «over» set signed words iter1
      out1)
    (iter, out)

/-- [frazil::fixed::add_kits]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.add_kits
  (out : Slice (Array (Array Std.U128 8#usize) 2#usize))
  («over» : Slice sources.OverE) (p : (Std.U32 × Std.U32))
  (words : Slice Std.U64) :
  Result (Slice (Array (Array Std.U128 8#usize) 2#usize))
  := do
  let (set, signed) := p
  let i := Slice.len out
  fixed.add_kits_loop { start := 0#usize, «end» := i } out «over» set signed
    words

/-- [frazil::fixed::verdict_masks]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.verdict_masks_loop0.body
  (second : seed_engine.keys.Keys) (iter : core.ops.range.Range Std.Usize)
  («over» : alloc.vec.Vec sources.OverE) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sources.OverE)) (alloc.vec.Vec sources.OverE))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some s =>
    let oe ← sources.OverE.new second s
    let over1 ← alloc.vec.Vec.push «over» oe
    ok (cont (iter1, over1))

/-- [frazil::fixed::verdict_masks]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.verdict_masks_loop0
  (iter : core.ops.range.Range Std.Usize) (second : seed_engine.keys.Keys)
  («over» : alloc.vec.Vec sources.OverE) :
  Result (alloc.vec.Vec sources.OverE)
  := do
  loop
    (fun (iter1, over1) => fixed.verdict_masks_loop0.body second iter1 over1)
    (iter, «over»)

/-- [frazil::fixed::verdict_masks]: loop body 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.verdict_masks_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some y =>
    let i ← sources.verdicts y
    let runs1 ← alloc.vec.Vec.push runs (i, 1#usize)
    ok (cont (iter1, runs1))

/-- [frazil::fixed::verdict_masks]: loop 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.verdict_masks_loop1
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, runs1) => fixed.verdict_masks_loop1.body iter1 runs1)
    (iter, runs)

/-- [frazil::fixed::verdict_masks]: loop body 2:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.verdict_masks_loop2.body
  (second : seed_engine.keys.Keys) («over» : alloc.vec.Vec sources.OverE)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
  2#usize))) (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (pieces : seed_engine.pieces.Pieces) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array (Array Std.U128 8#usize) 2#usize))) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × seed_engine.pieces.Pieces)
    (zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
    2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let s ← seed_engine.pieces.Pieces.impl.sets pieces
    let set ← Slice.index_usize s «at»
    let s1 := alloc.vec.Vec.deref runs
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let (pieces1, v1) ← seed_engine.pieces.Pieces.read pieces «at» s1 v
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
        (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)))) out
    let (s2, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v2)
    let s3 := alloc.vec.Vec.deref «over»
    let i ← sources.form second «at» set
    let words1 := deref_mut_back v1
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words1
    let s4 := alloc.vec.Vec.deref v3
    let s5 ← fixed.add_kits s2 s3 (set, i) s4
    let v4 := deref_mut_back2 s5
    let out1 := deref_mut_back1 v4
    ok (cont (iter1, out1, words1, pieces1))

/-- [frazil::fixed::verdict_masks]: loop 2:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.verdict_masks_loop2
  (iter : core.ops.range.Range Std.Usize) (second : seed_engine.keys.Keys)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
  2#usize))) (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (pieces : seed_engine.pieces.Pieces) («over» : alloc.vec.Vec sources.OverE)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
    2#usize)))
  := do
  loop
    (fun (iter1, out1, words1, pieces1) => fixed.verdict_masks_loop2.body
      second «over» runs iter1 out1 words1 pieces1)
    (iter, out, words, pieces)

/-- [frazil::fixed::verdict_masks]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.verdict_masks
  (p : profile.Profile) (second : seed_engine.keys.Keys)
  (rid : Array Std.U8 64#usize) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
    2#usize)))
  := do
  let a := Array.repeat 8#usize 0#u128
  let a1 := Array.repeat 2#usize a
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize (core.clone.CloneArray
      8#usize core.clone.CloneU128)) a1 count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize 8#usize
      (zeroize.Zeroize.Blanket U128.Insts.ZeroizeDefaultIsZeroes)))) v
  let i ← 2#usize * count
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let words ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let a2 ← sources.name rid
  let pieces ← seed_engine.pieces.Pieces.new second a2
  let «over» ←
    fixed.verdict_masks_loop0 { start := 0#usize, «end» := p.slots } second
      (alloc.vec.Vec.new sources.OverE)
  let runs ←
    fixed.verdict_masks_loop1 { start := 0#usize, «end» := count }
      (alloc.vec.Vec.new (Std.Usize × Std.Usize))
  let s ← seed_engine.pieces.Pieces.impl.sets pieces
  let i1 := Slice.len s
  fixed.verdict_masks_loop2 { start := 0#usize, «end» := i1 } second out words
    pieces «over» runs

/-- [frazil::fixed::planes]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.planes_loop.body
  (p : profile.Profile)
  (masks : Slice (Array (Array Std.U128 8#usize) 2#usize)) (slot : Std.Usize)
  (count : Std.Usize) (j : Std.Usize) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let c ← k / count
    let i ← k % count
    let i1 ← p.slots * i
    let i2 ← i1 + slot
    let a ← Slice.index_usize masks i2
    let _ ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize masks i2
    let a2 ← Array.index_usize a1 0#usize
    let i3 ← Array.index_usize a2 c
    let i4 ← i3 >>> j
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← i % 64#usize
    let i8 ← i6 <<< i7
    let i9 ← c * words
    let i10 ← i / 64#usize
    let i11 ← i9 + i10
    let (i12, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i11
    let i13 ← lift (i12 ||| i8)
    let out1 := index_mut_back i13
    ok (cont (iter1, out1))

/-- [frazil::fixed::planes]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.planes_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (masks : Slice (Array (Array Std.U128 8#usize) 2#usize)) (slot : Std.Usize)
  (count : Std.Usize) (j : Std.Usize) (words : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => fixed.planes_loop.body p masks slot count j words
      iter1 out1)
    (iter, out)

/-- [frazil::fixed::planes]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.planes
  (p : profile.Profile)
  (masks : Slice (Array (Array Std.U128 8#usize) 2#usize))
  (p1 : (Std.Usize × Std.Usize)) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (slot, count) := p1
  let words ← core.num.Usize.div_ceil count 64#usize
  let s ← profile.Profile.small p
  let i ← s.m * words
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let s1 ← profile.Profile.small p
  let i1 ← s1.m * count
  fixed.planes_loop { start := 0#usize, «end» := i1 } p masks slot count j
    words out

/-- [frazil::fixed::point]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.point_loop.body
  (planes : Array Std.U128 8#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize planes c
    let i1 ← i >>> j
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← lift (i2 &&& 1#u8)
    let i4 ← i3 <<< c
    let out1 ← lift (out ||| i4)
    ok (cont (iter1, out1))

/-- [frazil::fixed::point]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.point_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U128 8#usize)
  (j : Std.Usize) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => fixed.point_loop.body planes j iter1 out1)
    (iter, out)

/-- [frazil::fixed::point]:
    Source: 'frazil/src/fixed.rs' -/
@[reducible]
def _root_.frazil.fixed.point
  (planes : Array Std.U128 8#usize) (j : Std.Usize) : Result Std.U8 := do
  fixed.point_loop { start := 0#usize, «end» := 8#usize } planes j 0#u8

/-- [frazil::fixed::{frazil::fixed::Names}::encode]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Names.encode
  (self : fixed.Names) : Result (alloc.vec.Vec Std.U8) := do
  let a ← lift (core.num.U32.to_le_bytes self.signers)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice self.setup)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 ← lift (Array.to_slice self.last)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2

/-- [frazil::fixed::STACK]
    Source: 'frazil/src/fixed.rs' -/
@[global_simps, irreducible]
def _root_.frazil.fixed.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [frazil::fixed::_]
    Source: 'frazil/src/fixed.rs' -/
@[global_simps, irreducible]
def _root_.frazil.fixed._ : Result Unit := do
  let i ← 1#usize <<< 17#i32
  let i1 ← sources.SPAN
  massert (i1 < i)

/-- [frazil::fixed::{impl core::clone::Clone for frazil::fixed::Names}::clone]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Names.Insts.CoreCloneClone.clone
  (self : fixed.Names) : Result fixed.Names := do
  ok self

/-- Trait implementation: [frazil::fixed::{impl core::clone::Clone for frazil::fixed::Names}]
    Source: 'frazil/src/fixed.rs' -/
@[reducible]
def _root_.frazil.fixed.Names.Insts.CoreCloneClone : core.clone.Clone fixed.Names := {
  clone := fixed.Names.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::fixed::{impl core::marker::Copy for frazil::fixed::Names}]
    Source: 'frazil/src/fixed.rs' -/
@[reducible]
def _root_.frazil.fixed.Names.Insts.CoreMarkerCopy : core.marker.Copy fixed.Names := {
  cloneInst := fixed.Names.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::fixed::{impl core::marker::StructuralPartialEq for frazil::fixed::Names}]
    Source: 'frazil/src/fixed.rs' -/
@[reducible]
def _root_.frazil.fixed.Names.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq fixed.Names := {
}

/-- [frazil::fixed::{impl core::cmp::PartialEq<frazil::fixed::Names> for frazil::fixed::Names}::eq]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Names.Insts.CoreCmpPartialEqNames.eq
  (self : fixed.Names) (other : fixed.Names) : Result Bool := do
  if self.signers = other.signers
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.setup
        other.setup
    if b
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.last
        other.last
    else ok false
  else ok false

/-- Trait implementation: [frazil::fixed::{impl core::cmp::PartialEq<frazil::fixed::Names> for frazil::fixed::Names}]
    Source: 'frazil/src/fixed.rs' -/
@[reducible]
impl_def fixed.Names.Insts.CoreCmpPartialEqNames : core.cmp.PartialEq
  fixed.Names fixed.Names := {
  eq := fixed.Names.Insts.CoreCmpPartialEqNames.eq
  ne := core.cmp.PartialEq.ne.trait_default
    fixed.Names.Insts.CoreCmpPartialEqNames
}

/-- [frazil::fixed::{impl core::cmp::Eq for frazil::fixed::Names}::assert_fields_are_eq]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Names.Insts.CoreCmpEq.assert_fields_are_eq
  (self : fixed.Names) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::fixed::{impl core::cmp::Eq for frazil::fixed::Names}]
    Source: 'frazil/src/fixed.rs' -/
@[reducible]
def _root_.frazil.fixed.Names.Insts.CoreCmpEq : core.cmp.Eq fixed.Names := {
  partialEqInst := fixed.Names.Insts.CoreCmpPartialEqNames
  assert_fields_are_eq := fixed.Names.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil::fixed::{impl core::ops::drop::Drop for frazil::fixed::Moved}::drop]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Moved.Insts.CoreOpsDropDrop.drop
  (self : fixed.Moved) : Result fixed.Moved := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.lanes
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.gamma
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.digest
  ok { self with lanes := v, gamma := v1, digest := a }

/-- Trait implementation: [frazil::fixed::{impl core::ops::drop::Drop for frazil::fixed::Moved}]
    Source: 'frazil/src/fixed.rs' -/
@[reducible]
def _root_.frazil.fixed.Moved.Insts.CoreOpsDropDrop : core.ops.drop.Drop fixed.Moved := {
  drop := fixed.Moved.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::fixed::bound]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.bound
  (share : key.Share) (second : seed_engine.keys.Keys) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice share.group.kid)
  let i ← lift (UScalar.cast .U8 share.me)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let z ← seed_engine.keys.Keys.encode second
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil/second") s3
  let s4 ← lift (Array.to_slice a)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1

/-- [frazil::fixed::kept]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.kept
  (p : profile.Profile) (signers : Std.U32) (me : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i ← signers >>> me
  let i1 ← lift (i &&& 1#u32)
  let signs ← lift (UScalar.cast .Usize i1)
  let i2 ← profile.Profile.lanes p
  let i3 ← signs * i2
  let i4 ← signs * profile.GAMMA
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
  let i5 ← lift (UScalar.cast_fromBool .Usize b)
  let i6 ← i4 * i5
  ok (i3, i6)

/-- [frazil::fixed::{frazil::fixed::Moved}::put_vectors]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Moved.put_vectors_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v s
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← seed_engine.wire.put_values out s1 23#usize
    ok (cont (iter1, out1))

/-- [frazil::fixed::{frazil::fixed::Moved}::put_vectors]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Moved.put_vectors_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed.Moved.put_vectors_loop.body v iter1 out1)
    (iter, out)

/-- [frazil::fixed::{frazil::fixed::Moved}::put_vectors]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Moved.put_vectors
  (self : fixed.Moved) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.lanes
  let out1 ←
    fixed.Moved.put_vectors_loop { start := 0#usize, «end» := i } self.lanes
      out
  let s := alloc.vec.Vec.deref self.gamma
  seed_engine.wire.put_wide out1 s 49#usize

/-- [frazil::fixed::{frazil::fixed::Moved}::room]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Moved.room (self : fixed.Moved) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.lanes
  let i1 ← 3680#usize * i
  let i2 ← 204#usize + i1
  let i3 ← 7#usize * profile.GAMMA
  i2 + i3

/-- [frazil::fixed::{frazil::fixed::Moved}::sealed]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Moved.sealed
  (self : fixed.Moved) (bound : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← fixed.Moved.room self
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let vectors ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors
  let v2 ← fixed.Moved.put_vectors self v1
  let v3 ← fixed.Names.encode self.names
  let s := alloc.vec.Vec.deref v3
  let vectors1 := deref_mut_back v2
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors1
  let s1 := alloc.vec.Vec.deref v4
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ bound, s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil/moved") s2

/-- [frazil::fixed::{frazil::fixed::Moved}::fits]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Moved.fits
  (self : fixed.Moved) (share : key.Share) (second : seed_engine.keys.Keys) :
  Result Bool
  := do
  let b ← profile.Profile.fixed share.group.profile
  if b
  then
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.digest ()
    let z ← fixed.bound share second
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v
    let a ← fixed.Moved.sealed self s1
    let s2 ← lift (Array.to_slice a)
    seed_engine.hash.same s s2
  else ok false

/-- [frazil::fixed::{frazil::fixed::Moved}::encode]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Moved.encode
  (self : fixed.Moved) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← fixed.Moved.room self
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← fixed.Names.encode self.names
  let s := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let out1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.digest ()
  let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s1
  let out2 := deref_mut_back1 v5
  let (v6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let v7 ← fixed.Moved.put_vectors self v6
  ok (deref_mut_back2 v7)

/-- [frazil::fixed::{frazil::fixed::Moved}::decode]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Moved.decode_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  («over» : Std.U64) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (Std.Usize × Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», «over», v))
  | some _ =>
    let (v1, at1, over1) ← key.read_lane b «at» «over»
    let v2 ← alloc.vec.Vec.push v v1
    ok (cont (iter1, at1, over1, v2))

/-- [frazil::fixed::{frazil::fixed::Moved}::decode]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Moved.decode_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  («over» : Std.U64) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (Std.Usize × Std.U64 × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, at1, over1, v1) => fixed.Moved.decode_loop.body b iter1 at1
      over1 v1)
    (iter, «at», «over», v)

/-- [frazil::fixed::{frazil::fixed::Moved}::decode]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Moved.decode
  (share : key.Share) (b : Slice Std.U8) :
  Result (core.result.Result fixed.Moved seed_engine.Abort)
  := do
  let i := Slice.len b
  if i < 196#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← Slice.index_usize b 0#usize
    let i2 ← Slice.index_usize b 1#usize
    let i3 ← Slice.index_usize b 2#usize
    let i4 ← Slice.index_usize b 3#usize
    let signers ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i2, i3, i4 ]))
    let (lanes, gamma) ← fixed.kept share.group.profile signers share.me
    let i5 := Slice.len b
    let i6 ← 3680#usize * lanes
    let i7 ← 196#usize + i6
    let i8 ← seed_engine.wire.bytes gamma 49#usize
    let i9 ← i7 + i8
    if i5 != i9
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let a := Array.repeat 64#usize 0#u8
      let a1 := Array.repeat 64#usize 0#u8
      let a2 := Array.repeat 64#usize 0#u8
      let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) lanes
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 4#usize, «end» := 68#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 68#usize, «end» := 132#usize }
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let (s6, to_slice_mut_back2) ← lift (Array.to_slice_mut a2)
      let s7 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 132#usize, «end» := 196#usize }
      let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
      let digest := to_slice_mut_back2 s8
      let a3 := to_slice_mut_back1 s5
      let a4 := to_slice_mut_back s2
      let («at», «over», v1) ←
        fixed.Moved.decode_loop { start := 0#usize, «end» := lanes } b
          196#usize 0#u64 v
      let i10 ← seed_engine.large.P
      let (v2, _, over1) ← key.read b «at» gamma 49#usize i10 «over»
      let b1 ← ct.open core.core.marker.CopyBool (over1 != 0#u64)
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        ok (core.result.Result.Ok
          {
            names := { signers, setup := a4, last := a3 },
            lanes := v1,
            gamma := v2,
            digest
          })

/-- [frazil::fixed::program]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.program_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (senders : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : seed_engine.program.Program)
  (key1 : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Public)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public))) (seed_engine.program.Program × (alloc.vec.Vec
    (seed_engine.program.Wire × seed_engine.program.Public))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, key1))
  | some k =>
    let (_, i10) ←
      profile.Profile.piece
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } 0#usize k
    let (i11, _) ←
      profile.Profile.piece
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } 0#usize k
    let i12 ← i10 - i11
    let (form, c1) ←
      seed_engine.program.Program.given c seed_engine.program.Ring.Residue i12
        0#usize 0#u32
    let f1 ← seed_engine.program.Form.impl.linear form
    let i13 ←
      profile.Profile.arc
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } k senders
    let (p, c2) ← seed_engine.program.Program.open c1 f1 i13 0#usize
    let key2 ← alloc.vec.Vec.push key1 (form, p)
    ok (cont (iter1, c2, key2))

/-- [frazil::fixed::program]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.program_loop
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (senders : Std.Usize) (c : seed_engine.program.Program)
  (key1 : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Public)) :
  Result (seed_engine.program.Program × (alloc.vec.Vec
    (seed_engine.program.Wire × seed_engine.program.Public)))
  := do
  loop
    (fun (iter1, c1, key2) => fixed.program_loop.body f i i1 i2 i3 a i4 r i5 i6
      b s i7 i8 b1 g i9 senders iter1 c1 key2)
    (iter, c, key1)

/-- [frazil::fixed::program]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.program
  (p : profile.Profile) (terms : seed_engine.keys.Terms) (signers : Std.U32)
  (without : Std.U64) :
  Result (core.result.Result (seed_engine.program.Plan × fixed.Layout)
    seed_engine.Abort)
  := do
  let b ← profile.Profile.valid p
  if b
  then
    let b1 ← profile.Profile.serves p signers
    if b1
    then
      let b2 ← profile.Profile.fits p terms
      if b2
      then
        let i ← rule.SENDERS
        let b3 ← rule.holds without i
        let (p1, senders) ←
          if b3
          then
            do
            let senders1 ← profile.Profile.second_senders p
            ok (p, senders1)
          else do
               let senders1 ← p.f + 1#usize
               ok (p, senders1)
        let wide ← profile.Profile.all p1
        let i1 ← p1.f + 1#usize
        let narrow ← profile.Profile.arc p1 0#usize i1
        let i2 ← profile.Profile.all p1
        let b4 ← profile.Profile.folds p1
        let c ←
          profile.Profile.program p1 terms
            { preparers := i2, outsiders := 0#u32, wide, narrow, folds := b4 }
        let (c1, key1) ←
          fixed.program_loop { start := 0#usize, «end» := p1.n } p1.form 
            p1.t p1.n p1.f p1.slots p1.panels p1.digits p1.row p1.last 
            p1.level p1.late p1.seeds p1.cheaters p1.signers p1.firm 
            p1.guards p1.levers senders c (alloc.vec.Vec.new
            (seed_engine.program.Wire × seed_engine.program.Public))
        let b5 ←
          profile.Form.Insts.CoreCmpPartialEqForm.eq p1.form profile.Form.Three
        let (c2, gamma) ←
          if b5
          then
            do
            let (form, c3) ←
              seed_engine.program.Program.given c1
                seed_engine.program.Ring.Large profile.GAMMA 0#usize 0#u32
            let f ← seed_engine.program.Form.impl.linear form
            let i3 ← profile.Profile.arc p1 0#usize senders
            let (p2, c4) ← seed_engine.program.Program.open c3 f i3 0#usize
            ok (c4, some (form, p2))
          else ok (c1, none)
        let r ← seed_engine.program.Program.finish c2
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (val, { key := key1, gamma }))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (seed_engine.program.Plan × fixed.Layout) (core.convert.FromSame
            seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::fixed::body]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.body
  (signers : Std.U32) (setup : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 255#u8 8#usize
  let a ← lift (core.num.U32.to_le_bytes signers)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice setup)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [frazil::fixed::residues]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.residues_loop.body
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize)
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← i / 2#usize
    let i2 ← Slice.index_usize words i1
    let i3 ← i % 2#usize
    let i4 ← 32#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← lift (i6 &&& 8388607#u32)
    let x1 ← Slice.update x i i7
    let i8 ← Slice.index_usize x1 i
    let b ← ct.open core.core.marker.CopyBool (i8 >= mldsa.ring.Q)
    if b
    then
      let i9 ← seed_engine.pieces.Pieces.spare pieces «at» i
      let s ← Slice.update x1 i i9
      ok (cont (iter1, s))
    else ok (cont (iter1, x1))

/-- [frazil::fixed::residues]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.residues_loop
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  («at» : Std.Usize) (words : Slice Std.U64) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => fixed.residues_loop.body pieces «at» words iter1 x1)
    (iter, x)

/-- [frazil::fixed::residues]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.residues
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize)
  (words : Slice Std.U64) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len x
  fixed.residues_loop { start := 0#usize, «end» := i } pieces «at» words x

/-- [frazil::fixed::{frazil::fixed::Masks}::add_long]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Masks.add_long_loop.body
  (s : Std.Usize) (x : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : fixed.Masks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fixed.Masks)
    fixed.Masks)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (UScalar.cast .U64 weight)
    let term ← lift (core.num.U64.wrapping_mul i2 i3)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.long
    let i4 ← Array.index_usize profile.PLACES 0#usize
    let i5 ← i4 * s
    let i6 ← i5 + i
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i6
    let i8 ← lift (core.num.U64.wrapping_add i7 term)
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.long
    let i9 ← Array.index_usize profile.PLACES 0#usize
    let i10 ← i9 * s
    let i11 ← i10 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i11
    let v2 := index_mut_back i8
    let z := deref_mut_back v2
    ok (cont (iter1, { self with long := z }))

/-- [frazil::fixed::{frazil::fixed::Masks}::add_long]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Masks.add_long_loop
  (iter : core.ops.range.Range Std.Usize) (self : fixed.Masks) (s : Std.Usize)
  (x : Slice Std.U32) (weight : Std.U32) :
  Result fixed.Masks
  := do
  loop
    (fun (iter1, self1) => fixed.Masks.add_long_loop.body s x weight iter1
      self1)
    (iter, self)

/-- [frazil::fixed::{frazil::fixed::Masks}::add_long]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Masks.add_long
  (self : fixed.Masks) (s : Std.Usize) (x : Slice Std.U32) (weight : Std.U32) :
  Result fixed.Masks
  := do
  let i := Slice.len x
  fixed.Masks.add_long_loop { start := 0#usize, «end» := i } self s x weight

/-- [frazil::fixed::{frazil::fixed::Masks}::add_large]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Masks.add_large_loop.body
  (strings : Slice Std.U64) («by» : Array Std.U64 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U128))) (zeroize.Zeroizing (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← i % profile.GAMMA
    let i2 ← Slice.index_usize strings i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← i / profile.GAMMA
    let i5 ← Array.index_usize «by» i4
    let i6 ← lift (UScalar.cast .U128 i5)
    let term ← lift (core.num.U128.wrapping_mul i3 i6)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) z
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i
    let i8 ← lift (core.num.U128.wrapping_add i7 term)
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        v1 i
    let v2 := index_mut_back i8
    let z1 := deref_mut_back v2
    ok (cont (iter1, z1))

/-- [frazil::fixed::{frazil::fixed::Masks}::add_large]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Masks.add_large_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U128)) (strings : Slice Std.U64)
  («by» : Array Std.U64 2#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, z1) => fixed.Masks.add_large_loop.body strings «by» iter1 z1)
    (iter, z)

/-- [frazil::fixed::{frazil::fixed::Masks}::add_large]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Masks.add_large
  (self : fixed.Masks) (strings : Slice Std.U64) («by» : Array Std.U64 2#usize)
  :
  Result fixed.Masks
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) self.large
  let i := alloc.vec.Vec.len v
  let z ←
    fixed.Masks.add_large_loop { start := 0#usize, «end» := i } self.large
      strings «by»
  ok { self with large := z }

/-- [frazil::fixed::{frazil::fixed::Masks}::reduce]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Masks.reduce_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i2 ← seed_engine.fq.reduce_word i1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i
    let i3 ← lift (UScalar.cast .U64 i2)
    let v2 := index_mut_back i3
    let z1 := deref_mut_back v2
    ok (cont (iter1, z1))

/-- [frazil::fixed::{frazil::fixed::Masks}::reduce]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Masks.reduce_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, z1) => fixed.Masks.reduce_loop0.body iter1 z1)
    (iter, z)

/-- [frazil::fixed::{frazil::fixed::Masks}::reduce]: loop body 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Masks.reduce_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U128))) (zeroize.Zeroizing (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i
    let i2 ← seed_engine.large.reduce_long i1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        v1 i
    let i3 ← lift (UScalar.cast .U128 i2)
    let v2 := index_mut_back i3
    let z1 := deref_mut_back v2
    ok (cont (iter1, z1))

/-- [frazil::fixed::{frazil::fixed::Masks}::reduce]: loop 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Masks.reduce_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U128)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, z1) => fixed.Masks.reduce_loop1.body iter1 z1)
    (iter, z)

/-- [frazil::fixed::{frazil::fixed::Masks}::reduce]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Masks.reduce (self : fixed.Masks) : Result fixed.Masks := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.long
  let i := alloc.vec.Vec.len v
  let z ← fixed.Masks.reduce_loop0 { start := 0#usize, «end» := i } self.long
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) self.large
  let i1 := alloc.vec.Vec.len v1
  let z1 ←
    fixed.Masks.reduce_loop1 { start := 0#usize, «end» := i1 } self.large
  ok { long := z, large := z1 }

/-- [frazil::fixed::{frazil::fixed::Masks}::add_lanes]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Masks.add_lanes_loop.body
  («over» : Slice sources.OverQ) (set : Std.U32) (signed : Std.U32)
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : fixed.Masks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fixed.Masks)
    fixed.Masks)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some s =>
    let oq ← Slice.index_usize «over» s
    if s = 0#usize
    then
      let i ← sources.OverQ.of oq set
      let self1 ← fixed.Masks.add_long self s x i
      ok (cont (iter1, self1))
    else
      let i ← sources.OverQ.of oq signed
      let self1 ← fixed.Masks.add_long self s x i
      ok (cont (iter1, self1))

/-- [frazil::fixed::{frazil::fixed::Masks}::add_lanes]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Masks.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (self : fixed.Masks)
  («over» : Slice sources.OverQ) (set : Std.U32) (signed : Std.U32)
  (x : Slice Std.U32) :
  Result fixed.Masks
  := do
  loop
    (fun (iter1, self1) => fixed.Masks.add_lanes_loop.body «over» set signed x
      iter1 self1)
    (iter, self)

/-- [frazil::fixed::{frazil::fixed::Masks}::add_lanes]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Masks.add_lanes
  (self : fixed.Masks) («over» : Slice sources.OverQ) (p : (Std.U32 × Std.U32))
  (x : Slice Std.U32) :
  Result fixed.Masks
  := do
  let (set, signed) := p
  let i := Slice.len «over»
  fixed.Masks.add_lanes_loop { start := 0#usize, «end» := i } self «over» set
    signed x

/-- [frazil::fixed::draw]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.draw_loop0.body
  (second : seed_engine.keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (over_q : alloc.vec.Vec sources.OverQ) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sources.OverQ)) (alloc.vec.Vec sources.OverQ))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done over_q)
  | some s =>
    let oq ← sources.OverQ.new second s
    let over_q1 ← alloc.vec.Vec.push over_q oq
    ok (cont (iter1, over_q1))

/-- [frazil::fixed::draw]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.draw_loop0
  (iter : core.ops.range.Range Std.Usize) (second : seed_engine.keys.Keys)
  (over_q : alloc.vec.Vec sources.OverQ) :
  Result (alloc.vec.Vec sources.OverQ)
  := do
  loop
    (fun (iter1, over_q1) => fixed.draw_loop0.body second iter1 over_q1)
    (iter, over_q)

/-- [frazil::fixed::draw]: loop body 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.draw_loop1.body
  (second : seed_engine.keys.Keys) (over_p : sources.OverP)
  (over_q : alloc.vec.Vec sources.OverQ)
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  (out : fixed.Masks) (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.pieces.Pieces × fixed.Masks × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U64)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) fixed.Masks)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let s ← seed_engine.pieces.Pieces.impl.sets pieces
    let set ← Slice.index_usize s «at»
    let signed ← sources.form second «at» set
    let i ← Array.index_usize profile.PLACES 0#usize
    let i1 ← i / 4#usize
    let i2 ← profile.GAMMA / 2#usize
    let _ ← i1 + i2
    let i3 ← Array.index_usize profile.PLACES 0#usize
    let i4 ← i3 / 4#usize
    let i5 ← profile.GAMMA / 2#usize
    let i6 ← lift (Std.Usize.wrapping_add i4 i5)
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ (0#usize, i6) ]))
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let (pieces1, v1) ← seed_engine.pieces.Pieces.read pieces «at» s1 v
    let words1 := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words1
    let s2 := alloc.vec.Vec.deref v2
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) x
    let (s3, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v3)
    let s4 ← fixed.residues pieces1 «at» s2 s3
    let s5 := alloc.vec.Vec.deref over_q
    let v4 := deref_mut_back2 s4
    let x1 := deref_mut_back1 v4
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) x1
    let s6 := alloc.vec.Vec.deref v5
    let out1 ← fixed.Masks.add_lanes out s5 (set, signed) s6
    let i7 ← Array.index_usize profile.PLACES 0#usize
    let i8 ← i7 / 4#usize
    let (v6, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words1
    let i9 ← Array.index_usize profile.PLACES 0#usize
    let i10 ← i9 / 2#usize
    let (s7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) v6 { start := i10 }
    let i11 ← seed_engine.large.ROOM
    let s8 ← sources.mend pieces1 «at» i8 s7 i11
    let v7 := index_mut_back s8
    let words2 := deref_mut_back3 v7
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words2
    let i12 ← Array.index_usize profile.PLACES 0#usize
    let i13 ← i12 / 2#usize
    let s9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) v8 { start := i13 }
    let i14 ← sources.OverP.of over_p set
    let i15 ← sources.OverP.of over_p signed
    let out2 ← fixed.Masks.add_large out1 s9 (Array.make 2#usize [ i14, i15 ])
    let i16 ← «at» + 1#usize
    let i17 ← sources.SPAN
    let b ← core.num.Usize.is_multiple_of i16 i17
    if b
    then
      let out3 ← fixed.Masks.reduce out2
      ok (cont (iter1, pieces1, out3, words2, x1))
    else ok (cont (iter1, pieces1, out2, words2, x1))

/-- [frazil::fixed::draw]: loop 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.draw_loop1
  (iter : core.ops.range.Range Std.Usize) (second : seed_engine.keys.Keys)
  (pieces : seed_engine.pieces.Pieces) (over_p : sources.OverP)
  (over_q : alloc.vec.Vec sources.OverQ) (out : fixed.Masks)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result fixed.Masks
  := do
  loop
    (fun (iter1, pieces1, out1, words1, x1) => fixed.draw_loop1.body second
      over_p over_q iter1 pieces1 out1 words1 x1)
    (iter, pieces, out, words, x)

/-- [frazil::fixed::draw]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.draw
  (p : profile.Profile) (second : seed_engine.keys.Keys)
  (rid : Array Std.U8 64#usize) (p1 : (Std.Usize × Std.Usize)) :
  Result fixed.Masks
  := do
  let (lanes, gamma) := p1
  let s ← lift (Array.to_slice rid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil/key-move") s1
  let pieces ← seed_engine.pieces.Pieces.new second a
  let over_p ← sources.OverP.new second
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
  let i ← lift (UScalar.cast_fromBool .Usize b)
  let count ← profile.GAMMA * i
  let i1 ← 1#usize + lanes
  let over_q ←
    fixed.draw_loop0 { start := 0#usize, «end» := i1 } second
      (alloc.vec.Vec.new sources.OverQ)
  let i2 ← 1#usize + lanes
  let i3 ← Array.index_usize profile.PLACES 0#usize
  let i4 ← i2 * i3
  let long ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i4
  let i5 ← count + gamma
  let large ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i5
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) long
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U128.Insts.ZeroizeDefaultIsZeroes)) large
  let i6 ← Array.index_usize profile.PLACES 0#usize
  let i7 ← i6 / 2#usize
  let i8 ← i7 + profile.GAMMA
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i8
  let words ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i9 ← Array.index_usize profile.PLACES 0#usize
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i9
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let s2 ← seed_engine.pieces.Pieces.impl.sets pieces
  let i10 := Slice.len s2
  let out ←
    fixed.draw_loop1 { start := 0#usize, «end» := i10 } second pieces over_p
      over_q { long := z, large := z1 } words x
  fixed.Masks.reduce out

/-- [frazil::fixed::less]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.less_loop.body
  (points : Slice Std.U32) (masks : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize points i
    let i2 ← Slice.index_usize masks i
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← mldsa.ring.sub i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [frazil::fixed::less]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.less_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (masks : Slice Std.U64) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => fixed.less_loop.body points masks iter1 out1)
    (iter, out)

/-- [frazil::fixed::less]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.less
  (points : Slice Std.U32) (masks : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len points
  fixed.less_loop { start := 0#usize, «end» := i1 } points masks out

/-- [frazil::fixed::put_sums]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.put_sums_loop.body
  (shown : Slice Std.U32) (masks : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize masks i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← Slice.index_usize shown i
    let i4 ← mldsa.ring.add i2 i3
    let s ← Slice.update out i i4
    ok (cont (iter1, s))

/-- [frazil::fixed::put_sums]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.put_sums_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (shown : Slice Std.U32) (masks : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => fixed.put_sums_loop.body shown masks iter1 out1)
    (iter, out)

/-- [frazil::fixed::put_sums]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.put_sums
  (out : Slice Std.U32) (shown : Slice Std.U32) (masks : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len shown
  fixed.put_sums_loop { start := 0#usize, «end» := i } out shown masks

/-- [frazil::fixed::put_lanes]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.put_lanes_loop.body
  («from» : Std.Usize) (shown : Slice Std.U32) (masks : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (lanes : Slice (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U32))) (Slice (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some s =>
    let (v, index_mut_back) ← Slice.index_mut_usize lanes s
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := «from» }
    let i ← Array.index_usize profile.PLACES 0#usize
    let i1 ← s + 1#usize
    let i2 ← i * i1
    let i3 ← i2 + «from»
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) masks
        { start := i3 }
    let s3 ← fixed.put_sums s1 shown s2
    let v1 := index_mut_back1 s3
    let s4 := index_mut_back v1
    ok (cont (iter1, s4))

/-- [frazil::fixed::put_lanes]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.put_lanes_loop
  (iter : core.ops.range.Range Std.Usize)
  (lanes : Slice (alloc.vec.Vec Std.U32)) («from» : Std.Usize)
  (shown : Slice Std.U32) (masks : Slice Std.U64) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, lanes1) => fixed.put_lanes_loop.body «from» shown masks iter1
      lanes1)
    (iter, lanes)

/-- [frazil::fixed::put_lanes]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.put_lanes
  (lanes : Slice (alloc.vec.Vec Std.U32)) («from» : Std.Usize)
  (shown : Slice Std.U32) (masks : Slice Std.U64) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len lanes
  fixed.put_lanes_loop { start := 0#usize, «end» := i } lanes «from» shown
    masks

/-- [frazil::fixed::{frazil::fixed::Mover}::started]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.started
  (share : key.Share) (p : (seed_engine.keys.Keys × seed_engine.keys.Keys))
  (family : seed_engine.family.Family) (fresh : Array Std.U8 64#usize)
  (without : Std.U64) :
  Result (core.result.Result (fixed.Mover × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (keys, second) := p
  let i ← seed_engine.family.Family.impl.signers family
  let r ← fixed.program share.group.profile keys.terms i without
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plan, layout) := val
    let i1 ← seed_engine.family.Family.cheaters family
    let bears : Bool ←
      if i1 = share.group.profile.cheaters
      then ok true
      else do
           let i2 ← rule.MOVE_BOUND
           let b ← rule.holds without i2
           ok (¬ b)
    let b ← seed_engine.keys.Keys.beside second keys
    let same : Bool ←
      if b
      then
        do
        let s ← seed_engine.keys.Keys.family second
        let a ← seed_engine.family.Family.impl.digest family
        Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a
      else ok false
    let b1 ← key.Share.fits share keys
    if b1
    then
      if bears
      then
        if same
        then
          let i2 ← seed_engine.family.Family.impl.signers family
          let a := Array.repeat 64#usize 0#u8
          let salt ← seed_engine.name.Salt.draw keys share.group.kid fresh
          let a1 ← seed_engine.name.Salt.impl.bytes salt
          let s ← lift (Array.to_slice a1)
          let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
          let bound ← fixed.bound share second
          ok (core.result.Result.Ok
            ({
               layout,
               names := { signers := i2, setup := second.name, last := a },
               bound,
               waiting := (some (salt, plan)),
               run := none,
               masks := none,
               without
             }, out))
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (fixed.Mover × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil::fixed::{frazil::fixed::Mover}::new]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.new
  (share : key.Share) (keys : (seed_engine.keys.Keys × seed_engine.keys.Keys))
  (family : seed_engine.family.Family) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (fixed.Mover × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  fixed.Mover.started share keys family fresh 0#u64

/-- [frazil::fixed::{frazil::fixed::Mover}::holds]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.holds
  (self : fixed.Mover) (share : key.Share)
  (p : (seed_engine.keys.Keys × seed_engine.keys.Keys)) :
  Result Bool
  := do
  let (keys, second) := p
  let b ← key.Share.fits share keys
  if b
  then
    let z ← fixed.bound share second
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.bound
    let s1 := alloc.vec.Vec.deref v1
    seed_engine.hash.same s s1
  else ok false

/-- [frazil::fixed::{frazil::fixed::Mover}::give]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Mover.give_loop0.body
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (share : key.Share) (masks : fixed.Masks)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    (key.Share × fixed.Masks × seed_engine.run.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, masks, run))
  | some k =>
    let («from», «to») ← profile.Profile.piece share.group.profile 0#usize k
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) v k
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) share.lanes 0#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v1 { start := «from», «end» := «to» }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) masks.long
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        v2 { start := «from», «end» := «to» }
    let v3 ← fixed.less s s1
    let run1 ← seed_engine.run.Run.give_residues run w v3
    ok (cont (iter1, run1))

/-- [frazil::fixed::{frazil::fixed::Mover}::give]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Mover.give_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (share : key.Share) (masks : fixed.Masks) (run : seed_engine.run.Run) :
  Result (key.Share × fixed.Masks × seed_engine.run.Run)
  := do
  loop
    (fun (iter1, run1) => fixed.Mover.give_loop0.body v share masks iter1 run1)
    (iter, run)

/-- [frazil::fixed::{frazil::fixed::Mover}::give]: loop body 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Mover.give_loop1.body
  (share : key.Share) (masks : fixed.Masks)
  (iter : core.ops.range.Range Std.Usize) (form : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        share.gamma i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) masks.large
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← seed_engine.large.sub i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        form i
    let form1 := index_mut_back i4
    ok (cont (iter1, form1))

/-- [frazil::fixed::{frazil::fixed::Mover}::give]: loop 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Mover.give_loop1
  (iter : core.ops.range.Range Std.Usize) (share : key.Share)
  (masks : fixed.Masks) (form : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, form1) => fixed.Mover.give_loop1.body share masks iter1 form1)
    (iter, form)

/-- [frazil::fixed::{frazil::fixed::Mover}::give]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.give
  (self : fixed.Mover) (share : key.Share) (masks : fixed.Masks)
  (run : seed_engine.run.Run) :
  Result seed_engine.run.Run
  := do
  let i := alloc.vec.Vec.len self.layout.key
  let (share1, masks1, run1) ←
    fixed.Mover.give_loop0 { start := 0#usize, «end» := i } self.layout.key
      share masks run
  match self.layout.gamma with
  | none => ok run1
  | some p =>
    let (wire, _) := p
    let form ← alloc.vec.from_elem core.clone.CloneU64 0#u64 profile.GAMMA
    let form1 ←
      fixed.Mover.give_loop1 { start := 0#usize, «end» := profile.GAMMA }
        share1 masks1 form
    seed_engine.run.Run.give_large run1 wire form1

/-- [frazil::fixed::{frazil::fixed::Mover}::round]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.round
  (self : fixed.Mover) (share : key.Share)
  (p : (seed_engine.keys.Keys × seed_engine.keys.Keys)) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    fixed.Mover)
  := do
  let (keys, second) := p
  let (o, o1) := core.option.Option.take self.run
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with run := o1 })
  | some run =>
    let (r, run1) ← seed_engine.run.Run.take run keys b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← seed_engine.run.Run.impl.done run1
      let (n, o2, run2) ←
        if i = 0#usize
        then
          do
          let a ← seed_engine.run.Run.impl.rid run1
          let p1 ← fixed.kept share.group.profile self.names.signers share.me
          let masks ← fixed.draw share.group.profile second a p1
          let run3 ← fixed.Mover.give { self with run := o1 } share masks run1
          ok (self.names, some masks, run3)
        else ok (self.names, self.masks, run1)
      let (r1, run3) ← seed_engine.run.Run.send run2 keys
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok val,
          { self with names := n, run := (some run3), masks := o2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, { self with names := n, run := o1, masks := o2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, { self with run := o1 })

/-- [frazil::fixed::{frazil::fixed::Mover}::join]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.join
  (self : fixed.Mover) (keys : seed_engine.keys.Keys)
  (start : (seed_engine.name.Salt × seed_engine.program.Plan))
  (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    fixed.Mover)
  := do
  let r ← seed_engine.name.Request.decode b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let own ← fixed.body self.names.signers self.names.setup
    let b1 ←
      alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 val.body own
    if b1
    then
      let i ← rule.MOVE_BODY
      let b2 ← rule.holds self.without i
      if b2
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let (s, p) := start
        let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let r1 ← seed_engine.run.Run.start keys s val s1 p
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (run, out) := val1
          ok (core.result.Result.Ok out, { self with run := (some run) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, self)
    else
      let (s, p) := start
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let r1 ← seed_engine.run.Run.start keys s val s1 p
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (run, out) := val1
        ok (core.result.Result.Ok out, { self with run := (some run) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [frazil::fixed::{frazil::fixed::Mover}::step]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.step
  (self : fixed.Mover) (share : key.Share)
  (keys : (seed_engine.keys.Keys × seed_engine.keys.Keys)) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    fixed.Mover)
  := do
  let (k, _) := keys
  let (o, o1) := core.option.Option.take self.waiting
  let b1 ← fixed.Mover.holds { self with waiting := o1 } share keys
  let (self1, out) ←
    if b1
    then
      match o with
      | none =>
        do
        let (out1, self2) ←
          fixed.Mover.round { self with waiting := o1 } share keys b
        ok (self2, out1)
      | some p =>
        do
        let (out1, self2) ← fixed.Mover.join { self with waiting := o1 } k p b
        ok (self2, out1)
    else
      ok ({ self with waiting := o1 }, core.result.Result.Err
        seed_engine.Abort.Order)
  let b2 ← core.result.Result.is_err out
  if b2
  then ok (out, { self1 with run := none, masks := none })
  else ok (out, self1)

/-- [frazil::fixed::{frazil::fixed::Mover}::waits_for_verdict]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.waits_for_verdict (self : fixed.Mover) : Result Bool := do
  match self.run with
  | none => ok false
  | some run => seed_engine.run.Run.waits_for_verdict run

/-- [frazil::fixed::{frazil::fixed::Mover}::add]: loop body 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Mover.add_loop0.body
  (self : fixed.Mover) (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.Usize 2#usize)
  (i4 : Std.Usize) (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (masks : fixed.Masks)
  (run : seed_engine.run.Run) (iter : core.ops.range.Range Std.Usize)
  (out : fixed.Moved) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fixed.Moved)
    (fixed.Mover × fixed.Masks × fixed.Moved))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, masks, out))
  | some k =>
    let («from», _) ←
      profile.Profile.piece
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } 0#usize k
    let (_, p) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public))
        self.layout.key k
    let shown ← seed_engine.run.Run.public_residues run p
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.lanes)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) masks.long
    let s2 := alloc.vec.Vec.deref v
    let s3 ← fixed.put_lanes s1 «from» shown s2
    let v1 := deref_mut_back s3
    ok (cont (iter1, { out with lanes := v1 }))

/-- [frazil::fixed::{frazil::fixed::Mover}::add]: loop 0:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Mover.add_loop0
  (iter : core.ops.range.Range Std.Usize) (self : fixed.Mover)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (masks : fixed.Masks)
  (run : seed_engine.run.Run) (out : fixed.Moved) :
  Result (fixed.Mover × fixed.Masks × fixed.Moved)
  := do
  loop
    (fun (iter1, out1) => fixed.Mover.add_loop0.body self f i i1 i2 i3 a i4 r
      i5 i6 b s i7 i8 b1 g i9 masks run iter1 out1)
    (iter, out)

/-- [frazil::fixed::{frazil::fixed::Mover}::add]: loop body 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop_body]
def _root_.frazil.fixed.Mover.add_loop1.body
  (shown : seed_engine.program.Public) (masks : fixed.Masks)
  (run : seed_engine.run.Run) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) masks.large
    let i1 ← profile.GAMMA + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v1
        i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let s ← seed_engine.run.Run.public_wide run shown
    let i4 ← Slice.index_usize s i
    let i5 ← seed_engine.large.add i3 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let v2 := index_mut_back i5
    ok (cont (iter1, v2))

/-- [frazil::fixed::{frazil::fixed::Mover}::add]: loop 1:
    Source: 'frazil/src/fixed.rs' -/
@[rust_loop]
def _root_.frazil.fixed.Mover.add_loop1
  (iter : core.ops.range.Range Std.Usize) (shown : seed_engine.program.Public)
  (masks : fixed.Masks) (run : seed_engine.run.Run) (v : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => fixed.Mover.add_loop1.body shown masks run iter1 v1)
    (iter, v)

/-- [frazil::fixed::{frazil::fixed::Mover}::add]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.add
  (self : fixed.Mover) (p : profile.Profile) (masks : fixed.Masks)
  (run : seed_engine.run.Run) (out : fixed.Moved) :
  Result fixed.Moved
  := do
  let (self1, masks1, out1) ←
    fixed.Mover.add_loop0 { start := 0#usize, «end» := p.n } self p.form 
      p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late 
      p.seeds p.cheaters p.signers p.firm p.guards p.levers masks run out
  match self1.layout.gamma with
  | none => ok out1
  | some p1 =>
    let (_, shown) := p1
    let i := alloc.vec.Vec.len out1.gamma
    let v ←
      fixed.Mover.add_loop1 { start := 0#usize, «end» := i } shown masks1 run
        out1.gamma
    ok { out1 with gamma := v }

/-- [frazil::fixed::{frazil::fixed::Mover}::finish]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Mover.finish
  (self : fixed.Mover) (share : key.Share)
  (keys : (seed_engine.keys.Keys × seed_engine.keys.Keys))
  (reply : Slice Std.U8) :
  Result (core.result.Result fixed.Moved seed_engine.Abort)
  := do
  let (o, o1) := core.option.Option.take self.run
  let (o2, o3) := core.option.Option.take self.masks
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some run =>
    match o2 with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some masks =>
      let b ← fixed.Mover.holds { self with run := o1, masks := o3 } share keys
      if b
      then
        let (r, run1) ← seed_engine.run.Run.finish run reply
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let p ← fixed.kept share.group.profile self.names.signers share.me
          let a := Array.repeat 64#usize 0#u8
          let (lanes, gamma) := p
          let i ← Array.index_usize profile.PLACES 0#usize
          let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
          let v1 ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU32) v lanes
          let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 gamma
          let out ←
            fixed.Mover.add { self with run := o1, masks := o3 }
              share.group.profile masks run1
              {
                names := { self.names with last := val },
                lanes := v1,
                gamma := v2,
                digest := a
              }
          let v3 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) self.bound
          let s := alloc.vec.Vec.deref v3
          let a1 ← fixed.Moved.sealed out s
          ok (core.result.Result.Ok { out with digest := a1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            fixed.Moved (core.convert.FromSame seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::fixed::{frazil::fixed::Host}::started]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Host.started
  (group : key.Group) (terms : seed_engine.keys.Terms) (names : fixed.Names)
  (without : Std.U64) :
  Result (core.result.Result fixed.Host seed_engine.Abort)
  := do
  let r ← fixed.program group.profile terms names.signers without
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plan, _) := val
    let g ← key.Group.Insts.CoreCloneClone.clone group
    ok (core.result.Result.Ok
      { group := g, names, plan := (some plan), relay := none })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      fixed.Host (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil::fixed::{frazil::fixed::Host}::new]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Host.new
  (group : key.Group) (terms : seed_engine.keys.Terms) (signers : Std.U32)
  (setup : Array Std.U8 64#usize) :
  Result (core.result.Result fixed.Host seed_engine.Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  fixed.Host.started group terms { signers, setup, last := a } 0#u64

/-- [frazil::fixed::{frazil::fixed::Host}::request]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Host.request
  (self : fixed.Host) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × fixed.Host)
  := do
  let (o, o1) := core.option.Option.take self.plan
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with plan := o1 })
  | some plan =>
    let i := Slice.len messages
    if i != self.group.profile.n
    then
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with plan := o1 })
    else
      let r ← keygen.salts messages
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let body ← fixed.body self.names.signers self.names.setup
        let preparers ← profile.Profile.all self.group.profile
        let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let a ←
          seed_engine.name.Request.name
            {
              kid := self.group.kid,
              setup := self.group.setup,
              preparers,
              outsiders := 0#u32,
              body,
              salts := val
            } s
        let r1 ← seed_engine.relay.Relay.new plan a
        let v ←
          seed_engine.name.Request.encode
            {
              kid := self.group.kid,
              setup := self.group.setup,
              preparers,
              outsiders := 0#u32,
              body,
              salts := val
            }
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            v self.group.profile.n
        ok (core.result.Result.Ok v1,
          { self with plan := o1, relay := (some r1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r1, { self with plan := o1 })

/-- [frazil::fixed::{frazil::fixed::Host}::round]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Host.round
  (self : fixed.Host) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × fixed.Host)
  := do
  let (o, o1) := core.option.Option.take self.relay
  match o with
  | none => fixed.Host.request { self with relay := o1 } messages
  | some relay =>
    let (r, relay1) ← seed_engine.relay.Relay.round relay messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok val, { self with relay := (some relay1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r1, { self with relay := o1 })

/-- [frazil::fixed::{frazil::fixed::Host}::names]:
    Source: 'frazil/src/fixed.rs' -/
def _root_.frazil.fixed.Host.impl.names
  (self : fixed.Host) : Result (Option fixed.Names) := do
  match self.relay with
  | none => ok none
  | some relay =>
    let b ← seed_engine.relay.Relay.ended relay
    if b
    then
      let a ← seed_engine.relay.Relay.digest relay
      ok (some { self.names with last := a })
    else ok none

end frazil
