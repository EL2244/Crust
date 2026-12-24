-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.AllocSrcVecMod
import Rust.OutsideTables.Funs.Forms
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.Rule
import Rust.OutsideTables.Funs.Streams
import Rust.OutsideTables.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::draw::{impl core::ops::drop::Drop for outside_tables::draw::Drawn}::drop]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Drawn.Insts.CoreOpsDropDrop.drop
  (self : draw.Drawn) : Result draw.Drawn := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.r
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.u
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.scaled
  ok { self with r := v, u := v1, scaled := v2 }

/-- [outside_tables::draw::{impl core::default::Default for outside_tables::draw::Drawn}::default]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Drawn.Insts.CoreDefaultDefault.default : Result draw.Drawn := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U64)
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U64)
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default forms.Both
  let v3 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U64)
  ok { r := v, u := v1, wires := v2, scaled := v3 }

/-- [outside_tables::draw::loosen]: loop body 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.loosen_loop0_loop0.body
  (y : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : Slice forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice forms.Both))
    (Slice forms.Both))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some i =>
    let b ← Slice.index_usize wires y
    let i1 ← 2#usize * i
    let i2 ← 2#usize + i1
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) b.k i2
    let (b1, index_mut_back) ← Slice.index_mut_usize wires y
    let i3 ← 2#usize * i
    let i4 ← 1#usize + i3
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) b1.k i4
    let v := index_mut_back1 k
    let s := index_mut_back { b1 with k := v }
    ok (cont (iter1, s))

/-- [outside_tables::draw::loosen]: loop 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.loosen_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (wires : Slice forms.Both)
  (y : Std.Usize) :
  Result (Slice forms.Both)
  := do
  loop
    (fun (iter1, wires1) => draw.loosen_loop0_loop0.body y iter1 wires1)
    (iter, wires)

/-- [outside_tables::draw::loosen]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.loosen_loop0.body
  (p : profile.Profile) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (wires : Slice forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice forms.Both))
    (Slice forms.Both))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some y =>
    let i ← rule.KIT_FACTORS
    let b ← rule.holds without i
    let (wires1, r) ←
      if b
      then ok (wires, iter1)
      else
        do
        let i1 ← profile.Profile.slots p
        let s ←
          if y >= i1
          then
            do
            let i2 ← profile.Profile.slots p
            let i3 ← y % i2
            let b1 ← Slice.index_usize wires i3
            let first ← alloc.vec.CloneVec.clone core.clone.CloneU64 b1.p
            let (b2, index_mut_back) ← Slice.index_mut_usize wires y
            let (s1, index_mut_back1) ←
              alloc.vec.Vec.index_mut
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) 
                b2.p { start := 5#usize }
            let s2 ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) first
                { start := 5#usize }
            let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
            let v := index_mut_back1 s3
            ok (index_mut_back { b2 with p := v })
          else ok wires
        ok (s, iter1)
    let i1 ← rule.SCREENS
    let b1 ← rule.holds without i1
    let wires2 ←
      if b1
      then ok wires1
      else
        do
        let (b2, index_mut_back) ← Slice.index_mut_usize wires1 y
        let (s, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U64) b2.p { start := 1#usize, «end» := 5#usize }
        let s1 ← core.slice.Slice.fill core.clone.CloneU64 s 0#u64
        let v := index_mut_back1 s1
        let wires3 := index_mut_back { b2 with p := v }
        let (b3, index_mut_back2) ← Slice.index_mut_usize wires3 y
        let (_, index_mut_back3) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            seed_engine.k.K) b3.k 0#usize
        let v1 := index_mut_back3 seed_engine.k.K.ZERO
        ok (index_mut_back2 { b3 with k := v1 })
    let i2 ← rule.FACTORS
    let b2 ← rule.holds without i2
    let i3 ← if b2
             then ok 0#usize
             else profile.Profile.keepers p
    let wires3 ←
      draw.loosen_loop0_loop0 { start := 0#usize, «end» := i3 } wires2 y
    ok (cont (r, wires3))

/-- [outside_tables::draw::loosen]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.loosen_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (wires : Slice forms.Both) (without : Std.U64) :
  Result (Slice forms.Both)
  := do
  loop
    (fun (iter1, wires1) => draw.loosen_loop0.body p without iter1 wires1)
    (iter, wires)

/-- [outside_tables::draw::loosen]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.loosen
  (p : profile.Profile) (wires : Slice forms.Both) (without : Std.U64) :
  Result (Slice forms.Both)
  := do
  let i := Slice.len wires
  draw.loosen_loop0 { start := 0#usize, «end» := i } p wires without

/-- [outside_tables::draw::widen]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.widen_loop.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let i2 ← lift (UScalar.cast .U64 i1)
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [outside_tables::draw::widen]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.widen_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.widen_loop.body x iter1 out1)
    (iter, out)

/-- [outside_tables::draw::widen]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.widen (x : Slice Std.U32) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len x
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len x
  draw.widen_loop { start := 0#usize, «end» := i1 } x out

/-- [outside_tables::draw::scale]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.scale
  (big : frazil.draw.Modulus) (x : Std.U64) (coin : Std.U64) :
  Result Std.U32
  := do
  let i ← lift (UScalar.cast .U128 x)
  let (_, value) ← frazil.draw.Modulus.divide big i
  let i1 ← lift (UScalar.cast .U128 coin)
  let (_, coin1) ← frazil.draw.Modulus.divide big i1
  let i2 ← lift (UScalar.cast .U128 value)
  let i3 ← i2 <<< frazil.profile.CIRCLE
  let i4 ← lift (UScalar.cast .U128 coin1)
  let i5 ← lift (core.num.U128.wrapping_add i3 i4)
  let (i6, _) ← frazil.draw.Modulus.divide big i5
  ok (UScalar.cast .U32 i6)

/-- [outside_tables::draw::fold]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.fold_loop.body
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done totals)
  | some i =>
    let i1 ← Slice.index_usize totals i
    let i2 ← seed_engine.large.reduce_long i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let s ← Slice.update totals i i3
    ok (cont (iter1, s))

/-- [outside_tables::draw::fold]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.fold_loop
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, totals1) => draw.fold_loop.body iter1 totals1)
    (iter, totals)

/-- [outside_tables::draw::fold]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.fold (totals : Slice Std.U128) : Result (Slice Std.U128) := do
  let i := Slice.len totals
  draw.fold_loop { start := 0#usize, «end» := i } totals

/-- [outside_tables::draw::add_row]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.add_row_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize into i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update into i i3
    ok (cont (iter1, s))

/-- [outside_tables::draw::add_row]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (into : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => draw.add_row_loop.body x iter1 into1)
    (iter, into)

/-- [outside_tables::draw::add_row]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.add_row
  (sums : Slice Std.U64) (row : Std.Usize) (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len x
  let i1 ← i * row
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) sums
      { start := i1 }
  let i2 := Slice.len x
  let (into, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s { «end» := i2 }
  let i3 := Slice.len x
  let into1 ← draw.add_row_loop { start := 0#usize, «end» := i3 } x into
  let s1 := index_mut_back1 into1
  ok (index_mut_back s1)

/-- [outside_tables::draw::add_strings]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.add_strings_loop.body
  (x : Slice Std.U64) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← lift (UScalar.cast .U128 weight)
    let i5 ← lift (core.num.U128.wrapping_mul i3 i4)
    let i6 ← lift (core.num.U128.wrapping_add i1 i5)
    let s ← Slice.update sums i i6
    ok (cont (iter1, s))

/-- [outside_tables::draw::add_strings]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.add_strings_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (x : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, sums1) => draw.add_strings_loop.body x weight iter1 sums1)
    (iter, sums)

/-- [outside_tables::draw::add_strings]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.add_strings
  (sums : Slice Std.U128) (x : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U128)
  := do
  let i := Slice.len x
  draw.add_strings_loop { start := 0#usize, «end» := i } sums x weight

/-- [outside_tables::draw::{outside_tables::draw::Sums}::add]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Sums.add
  (self : draw.Sums) (p : ((Slice Std.U64) × (Slice Std.U64)))
  (weight : (Std.U64 × Std.Usize)) (folds : Bool) :
  Result draw.Sums
  := do
  let (p1, k) := p
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.p)
  let (i, i1) := weight
  let s1 ← draw.add_strings s p1 i
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.k)
  let i2 ← lift (i1 &&& 15#usize)
  let s3 ← draw.add_row s2 i2 k
  let v := deref_mut_back1 s3
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v)
  let i3 ← i1 >>> 4#i32
  let i4 ← 16#usize + i3
  let s5 ← draw.add_row s4 i4 k
  if folds
  then
    let v1 := deref_mut_back s1
    let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v1)
    let s7 ← draw.fold s6
    let v2 := deref_mut_back3 s7
    let v3 := deref_mut_back2 s5
    ok { p := v2, k := v3 }
  else
    let v1 := deref_mut_back s1
    let v2 := deref_mut_back2 s5
    ok { p := v1, k := v2 }

/-- [outside_tables::draw::LONG]
    Source: 'outside-tables/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.draw.LONG : Result Std.Usize := 1#usize <<< 14#i32

/-- [outside_tables::draw::SPAN]
    Source: 'outside-tables/src/draw.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.draw.SPAN : Result Std.Usize := draw.LONG

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_kit]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Task.add_kit_loop.body
  (i : Std.Usize) (w : Array Std.U32 8#usize) (count : Std.Usize)
  (piece : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let i1 ← c * count
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let i4 ← Array.index_usize w c
    let i5 ← lift (core.num.U32.wrapping_mul piece i4)
    let i6 ← lift (core.num.U32.wrapping_add i3 i5)
    let i7 ← c * count
    let i8 ← i7 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i8
    let v1 := index_mut_back i6
    ok (cont (iter1, v1))

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_kit]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Task.add_kit_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (w : Array Std.U32 8#usize) (v : alloc.vec.Vec Std.U32) (count : Std.Usize)
  (piece : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => draw.Task.add_kit_loop.body i w count piece iter1 v1)
    (iter, v)

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_kit]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Task.add_kit
  (self : draw.Task) (p : (Std.Usize × Std.Usize)) (w : Array Std.U32 8#usize)
  (own : (Std.U64 × Std.Usize)) (slot : draw.Slot) :
  Result draw.Slot
  := do
  let («at», i) := p
  let i1 ← 128#usize * slot.here
  let i2 ← self.each * i
  let i3 ← i1 + i2
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) slot.words { start := i3 }
  let (x, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
      { «end» := self.each }
  let count := alloc.vec.Vec.len slot.sums
  let i4 ← slot.here + i
  let (i5, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      Std.Usize)) slot.runs i4
  let i6 ← self.strings + 1#usize
  let (s1, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) x { «end» := i6 }
  let i7 ← seed_engine.large.ROOM
  let s2 ← frazil.sources.mend self.pieces «at» i5 s1 i7
  let x1 := index_mut_back2 s2
  let i8 ← Slice.index_usize x1 1#usize
  let i9 ← Slice.index_usize x1 0#usize
  let piece ← draw.scale self.big i8 i9
  let v ←
    draw.Task.add_kit_loop { start := 0#usize, «end» := self.e.m } i w
      slot.scaled count piece
  let (s3, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice draw.Sums)
      slot.sums i
  let s4 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x1
      { start := 1#usize }
  let (s5, s6) ← core.slice.Slice.split_at s4 self.strings
  let i10 ← «at» + 1#usize
  let i11 ← draw.SPAN
  let b ← core.num.Usize.is_multiple_of i10 i11
  let s7 ← draw.Sums.add s3 (s5, s6) own b
  let v1 := index_mut_back3 s7
  let s8 := index_mut_back1 x1
  let v2 := index_mut_back s8
  ok { slot with sums := v1, scaled := v, words := v2 }

/-- [outside_tables::draw::add_rounded]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.add_rounded_loop.body
  (x : Array Std.U32 256#usize) (n : Std.Usize)
  (weights : Array Std.U64 256#usize) (mask : Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some k =>
    let i ← Array.index_usize x k
    let i1 ← lift (UScalar.cast .U64 i)
    let r ← lift (i1 &&& mask)
    let i2 ← seed_engine.large.P
    let i3 ← lift (i2 &&& mask)
    let i4 ← lift (core.num.U64.wrapping_mul r i3)
    let i5 ← n - 1#usize
    let i6 ← 1#u64 <<< i5
    let i7 ← lift (core.num.U64.wrapping_add i4 i6)
    let up ← i7 >>> n
    let i8 ← seed_engine.large.P
    let i9 ← i8 >>> n
    let i10 ← lift (core.num.U64.wrapping_mul r i9)
    let piece ← lift (core.num.U64.wrapping_add i10 up)
    let i11 ← Slice.index_usize «to» k
    let i12 ← lift (UScalar.cast .U128 piece)
    let i13 ← Array.index_usize weights k
    let i14 ← lift (UScalar.cast .U128 i13)
    let i15 ← lift (core.num.U128.wrapping_mul i12 i14)
    let i16 ← lift (core.num.U128.wrapping_add i11 i15)
    let s ← Slice.update «to» k i16
    ok (cont (iter1, s))

/-- [outside_tables::draw::add_rounded]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.add_rounded_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U128)
  (x : Array Std.U32 256#usize) (n : Std.Usize)
  (weights : Array Std.U64 256#usize) (mask : Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, to1) => draw.add_rounded_loop.body x n weights mask iter1 to1)
    (iter, «to»)

/-- [outside_tables::draw::add_rounded]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.add_rounded
  («to» : Slice Std.U128) (x : Array Std.U32 256#usize) (n : Std.Usize)
  (weights : Array Std.U64 256#usize) :
  Result (Slice Std.U128)
  := do
  let mask ← seed_engine.gr.mask n
  draw.add_rounded_loop { start := 0#usize, «end» := 256#usize } «to» x n
    weights mask

/-- [outside_tables::draw::add_plane]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.add_plane_loop.body
  (x : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plane)
  | some i =>
    let i1 ← Slice.index_usize plane i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U32.wrapping_mul i2 weight)
    let i4 ← lift (core.num.U32.wrapping_add i1 i3)
    let s ← Slice.update plane i i4
    ok (cont (iter1, s))

/-- [outside_tables::draw::add_plane]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.add_plane_loop
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U32)
  (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, plane1) => draw.add_plane_loop.body x weight iter1 plane1)
    (iter, plane)

/-- [outside_tables::draw::add_plane]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.add_plane
  (plane : Slice Std.U32) (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len plane
  draw.add_plane_loop { start := 0#usize, «end» := i } plane x weight

/-- [outside_tables::draw::split]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.split_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i ← Slice.index_usize words k
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Slice.index_usize words k
    let i3 ← i2 >>> 32#i32
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← 2#usize * k
    let x1 ← Array.update x i5 i1
    let i6 ← 2#usize * k
    let i7 ← i6 + 1#usize
    let a ← Array.update x1 i7 i4
    ok (cont (iter1, a))

/-- [outside_tables::draw::split]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.split_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (x : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, x1) => draw.split_loop.body words iter1 x1)
    (iter, x)

/-- [outside_tables::draw::split]:
    Source: 'outside-tables/src/draw.rs' -/
@[reducible]
def _root_.outside_tables.draw.split
  (words : Slice Std.U64) (x : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  draw.split_loop { start := 0#usize, «end» := 128#usize } words x

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_attempt]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Task.add_attempt_loop.body
  (a : Array Std.U32 256#usize) (i : Std.Usize) (w : Array Std.U32 8#usize)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let i2 ← i1 * c
    let i3 ← i2 + i
    let i4 ← 256#usize * i3
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i4 }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s
        { «end» := 256#usize }
    let s2 ← lift (Array.to_slice a)
    let i5 ← Array.index_usize w c
    let s3 ← draw.add_plane s1 s2 i5
    let s4 := index_mut_back1 s3
    let v1 := index_mut_back s4
    ok (cont (iter1, v1))

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_attempt]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Task.add_attempt_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (i : Std.Usize) (w : Array Std.U32 8#usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => draw.Task.add_attempt_loop.body a i w i1 iter1 v1)
    (iter, v)

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_attempt]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Task.add_attempt
  (self : draw.Task) (i : Std.Usize) (w : Array Std.U32 8#usize)
  (slot : draw.Slot) :
  Result (draw.Task × draw.Slot)
  := do
  let i1 ← 128#usize * i
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) slot.words { start := i1 }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) s { «end» := 128#usize }
  let a ← draw.split s1 self.x
  let v ←
    draw.Task.add_attempt_loop { start := 0#usize, «end» := self.e.m } a i w
      slot.here slot.planes
  let i2 ← 256#usize * i
  let (s2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U128) slot.long { start := i2 }
  let (s3, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U128) s2
      { «end» := 256#usize }
  let s4 ← draw.add_rounded s3 a self.n self.weights
  let s5 := index_mut_back1 s4
  let v1 := index_mut_back s5
  ok ({ self with x := a }, { slot with planes := v, long := v1 })

/-- [outside_tables::draw::{outside_tables::draw::Over}::large]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Over.large (self : draw.Over) (set : Std.U32) : Result Std.U64 := do
  let v ← Array.index_usize self.p 0#usize
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let i3 ← lift (i &&& i2)
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i3
  let v1 ← Array.index_usize self.p 1#usize
  let i5 ← lift (UScalar.cast .Usize set)
  let i6 ← i5 >>> self.half
  let i7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i6
  seed_engine.large.mul i4 i7

/-- [outside_tables::draw::{outside_tables::draw::Task}::weigh]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Task.weigh_loop.body
  (v : alloc.vec.Vec draw.Over) (set : Std.U32) (slots : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let weight ←
      if i < slots
      then
        do
        let o1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.Over)
            v i
        draw.Over.large o1 set
      else do
           let i1 ← i - slots
           Array.index_usize a i1
    let a1 ← Array.update a i weight
    ok (cont (iter1, a1))

/-- [outside_tables::draw::{outside_tables::draw::Task}::weigh]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Task.weigh_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec draw.Over)
  (a : Array Std.U64 256#usize) (set : Std.U32) (slots : Std.Usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, a1) => draw.Task.weigh_loop.body v set slots iter1 a1)
    (iter, a)

/-- [outside_tables::draw::{outside_tables::draw::Task}::weigh]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Task.weigh (self : draw.Task) (set : Std.U32) : Result draw.Task := do
  let slots := alloc.vec.Vec.len self.over
  let a ←
    draw.Task.weigh_loop { start := 0#usize, «end» := 256#usize } self.over
      self.weights set slots
  ok { self with weights := a }

/-- [outside_tables::draw::{outside_tables::draw::Over}::of]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Over.of
  (self : draw.Over) (set : Std.U32) : Result (Std.U64 × Std.Usize) := do
  let i ← draw.Over.large self set
  let i1 ← frazil.sources.OverE.of self.e set
  let i2 ← lift (UScalar.cast .Usize i1)
  ok (i, i2)

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_set]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Task.add_set_loop0.body
  (w : Array Std.U32 8#usize) (iter : core.ops.range.Range Std.Usize)
  (self : draw.Task) (slot : draw.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Task ×
    draw.Slot) (draw.Task × draw.Slot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, slot))
  | some i =>
    let (self1, slot1) ← draw.Task.add_attempt self i w slot
    ok (cont (iter1, self1, slot1))

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_set]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Task.add_set_loop0
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) (slot : draw.Slot)
  (w : Array Std.U32 8#usize) :
  Result (draw.Task × draw.Slot)
  := do
  loop
    (fun (iter1, self1, slot1) => draw.Task.add_set_loop0.body w iter1 self1
      slot1)
    (iter, self, slot)

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_set]: loop body 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Task.add_set_loop1.body
  (self : draw.Task) («at» : Std.Usize) (w : Array Std.U32 8#usize)
  (own : (Std.U64 × Std.Usize)) (iter : core.ops.range.Range Std.Usize)
  (slot : draw.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Slot) draw.Slot)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slot)
  | some i =>
    let slot1 ← draw.Task.add_kit self («at», i) w own slot
    ok (cont (iter1, slot1))

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_set]: loop 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Task.add_set_loop1
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) («at» : Std.Usize)
  (slot : draw.Slot) (w : Array Std.U32 8#usize) (own : (Std.U64 × Std.Usize))
  :
  Result draw.Slot
  := do
  loop
    (fun (iter1, slot1) => draw.Task.add_set_loop1.body self «at» w own iter1
      slot1)
    (iter, slot)

/-- [outside_tables::draw::{outside_tables::draw::Task}::add_set]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Task.add_set
  (self : draw.Task) («at» : Std.Usize) (s : Std.Usize) (slot : draw.Slot) :
  Result (draw.Task × draw.Slot)
  := do
  let s1 ← seed_engine.pieces.Pieces.impl.sets self.pieces
  let set ← Slice.index_usize s1 «at»
  let w ← frazil.draw.OverRing.of slot.ring set
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.Over)
      self.over s
  let own ← draw.Over.of o set
  let s2 := alloc.vec.Vec.deref slot.runs
  let (p, v) ← seed_engine.pieces.Pieces.read self.pieces «at» s2 slot.words
  let self1 ←
    if slot.here > 0#usize
    then draw.Task.weigh { self with pieces := p } set
    else ok { self with pieces := p }
  let (self2, slot1) ←
    draw.Task.add_set_loop0 { start := 0#usize, «end» := slot.here } self1
      { slot with words := v } w
  let i := alloc.vec.Vec.len slot1.sums
  let slot2 ←
    draw.Task.add_set_loop1 { start := 0#usize, «end» := i } self2 «at» slot1 w
      own
  ok (self2, slot2)

/-- [outside_tables::draw::weigh_row]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.weigh_row_loop.body
  (row : Slice Std.U64) (weight : seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (out : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 4#usize * i
    let x ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) row
        { start := i1 }
    let k ← Slice.index_usize out i
    let i2 ← Slice.index_usize x 0#usize
    let i3 ← Slice.index_usize x 1#usize
    let i4 ← Slice.index_usize x 2#usize
    let i5 ← Slice.index_usize x 3#usize
    let k1 ←
      seed_engine.k.K.times (Array.make 4#usize [ i2, i3, i4, i5 ]) weight
    let k2 ← seed_engine.k.K.plus k k1
    let s ← Slice.update out i k2
    ok (cont (iter1, s))

/-- [outside_tables::draw::weigh_row]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.weigh_row_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64)
  (weight : seed_engine.k.K) (out : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => draw.weigh_row_loop.body row weight iter1 out1)
    (iter, out)

/-- [outside_tables::draw::weigh_row]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.weigh_row
  (row : Slice Std.U64) (weight : seed_engine.k.K)
  (out : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  let i := Slice.len out
  draw.weigh_row_loop { start := 0#usize, «end» := i } row weight out

/-- [outside_tables::draw::reduce_large]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.reduce_large_loop.body
  (sums : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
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
    let i2 ← seed_engine.large.reduce_long i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [outside_tables::draw::reduce_large]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.reduce_large_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.reduce_large_loop.body sums iter1 out1)
    (iter, out)

/-- [outside_tables::draw::reduce_large]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.reduce_large
  (sums : Slice Std.U128) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len sums
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len sums
  draw.reduce_large_loop { start := 0#usize, «end» := i1 } sums out

/-- [outside_tables::draw::{outside_tables::draw::Sums}::finish]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Sums.finish_loop.body
  (v : alloc.vec.Vec Std.U64) (e : seed_engine.small.Small) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec seed_engine.k.K)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some a =>
    let weight ←
      if a < 16#usize
      then ok a
      else do
           let i ← a - 16#usize
           i <<< 4#i32
    let i ← weight >>> e.m
    if i = 0#usize
    then
      let i1 ← 4#usize * count
      let i2 ← i1 * a
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U64) v { start := i2 }
      let i3 ← lift (UScalar.cast .U8 weight)
      let k ← seed_engine.k.K.embed e i3
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
      let s2 ← draw.weigh_row s k s1
      let v2 := deref_mut_back s2
      ok (cont (iter1, v2))
    else ok (cont (iter1, v1))

/-- [outside_tables::draw::{outside_tables::draw::Sums}::finish]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Sums.finish_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (e : seed_engine.small.Small) (count : Std.Usize)
  (v1 : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, v2) => draw.Sums.finish_loop.body v e count iter1 v2)
    (iter, v1)

/-- [outside_tables::draw::{outside_tables::draw::Sums}::finish]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Sums.finish
  (self : draw.Sums) (e : seed_engine.small.Small) : Result forms.Both := do
  let i := alloc.vec.Vec.len self.k
  let count ← i / 128#usize
  let s := alloc.vec.Vec.deref self.p
  let v ← draw.reduce_large s
  let v1 ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO count
  let v2 ←
    draw.Sums.finish_loop { start := 0#usize, «end» := 32#usize } self.k e
      count v1
  ok { p := v, k := v2 }

/-- [outside_tables::draw::{outside_tables::draw::Task}::slot]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Task.slot_loop0.body
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : draw.Task)
  (slot : draw.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Task ×
    draw.Slot) (draw.Task × draw.Slot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, slot))
  | some «at» =>
    let (self1, slot1) ← draw.Task.add_set self «at» s slot
    ok (cont (iter1, self1, slot1))

/-- [outside_tables::draw::{outside_tables::draw::Task}::slot]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Task.slot_loop0
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) (s : Std.Usize)
  (slot : draw.Slot) :
  Result (draw.Task × draw.Slot)
  := do
  loop
    (fun (iter1, self1, slot1) => draw.Task.slot_loop0.body s iter1 self1
      slot1)
    (iter, self, slot)

/-- [outside_tables::draw::{outside_tables::draw::Task}::slot]: loop body 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Task.slot_loop1.body
  (s : Std.Usize) (v : alloc.vec.Vec Std.U128) (slots : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : draw.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Drawn)
    draw.Drawn)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 256#usize * i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) v { start := i1 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U128) s1
        { «end» := 256#usize }
    let v1 ← draw.reduce_large s2
    let i2 ← slots * i
    let i3 ← i2 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) out.u i3
    let v2 := index_mut_back v1
    ok (cont (iter1, { out with u := v2 }))

/-- [outside_tables::draw::{outside_tables::draw::Task}::slot]: loop 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Task.slot_loop1
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize)
  (v : alloc.vec.Vec Std.U128) (out : draw.Drawn) (slots : Std.Usize) :
  Result draw.Drawn
  := do
  loop
    (fun (iter1, out1) => draw.Task.slot_loop1.body s v slots iter1 out1)
    (iter, out)

/-- [outside_tables::draw::{outside_tables::draw::Task}::slot]: loop body 2:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Task.slot_loop2.body
  (self : draw.Task) (s : Std.Usize) (v : alloc.vec.Vec draw.Sums)
  (slots : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : draw.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Drawn)
    (draw.Task × draw.Drawn))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.Sums) v i
    let b ← draw.Sums.finish s1 self.e
    let i1 ← slots * i
    let i2 ← i1 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        forms.Both) out.wires i2
    let v1 := index_mut_back b
    ok (cont (iter1, { out with wires := v1 }))

/-- [outside_tables::draw::{outside_tables::draw::Task}::slot]: loop 2:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Task.slot_loop2
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) (s : Std.Usize)
  (v : alloc.vec.Vec draw.Sums) (out : draw.Drawn) (slots : Std.Usize) :
  Result (draw.Task × draw.Drawn)
  := do
  loop
    (fun (iter1, out1) => draw.Task.slot_loop2.body self s v slots iter1 out1)
    (iter, out)

/-- [outside_tables::draw::{outside_tables::draw::Task}::slot]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Task.slot
  (self : draw.Task) (s : Std.Usize) (slot : draw.Slot) (out : draw.Drawn) :
  Result (draw.Task × draw.Slot × draw.Drawn)
  := do
  let slots := alloc.vec.Vec.len self.over
  let b ← alloc.vec.Vec.is_empty Global slot.words
  let sets ←
    if b
    then ok 0#usize
    else
      do
      let s1 ← seed_engine.pieces.Pieces.impl.sets self.pieces
      ok (Slice.len s1)
  let (self1, slot1) ←
    draw.Task.slot_loop0 { start := 0#usize, «end» := sets } self s slot
  let out1 ←
    draw.Task.slot_loop1 { start := 0#usize, «end» := slot1.here } s 
      slot1.long out slots
  let i := alloc.vec.Vec.len slot1.sums
  let (self2, out2) ←
    draw.Task.slot_loop2 { start := 0#usize, «end» := i } self1 s slot1.sums
      out1 slots
  let s1 := alloc.vec.Vec.deref slot1.planes
  let v ← draw.widen s1
  let v1 ← alloc.vec.Vec.push out2.r v
  let s2 := alloc.vec.Vec.deref slot1.scaled
  let v2 ← draw.widen s2
  let v3 ← alloc.vec.Vec.push out2.scaled v2
  ok (self2, slot1, { out2 with r := v1, scaled := v3 })

/-- [outside_tables::draw::kit_words]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.kit_words (p : profile.Profile) : Result Std.Usize := do
  let a ← profile.Profile.wires p
  let i ← Array.index_usize a 0#usize
  let i1 ← i + 1#usize
  let a1 ← profile.Profile.wires p
  let i2 ← Array.index_usize a1 1#usize
  let i3 ← 4#usize * i2
  i1 + i3

/-- [outside_tables::draw::double]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.double_loop.body
  (factor : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out
        set
    let i1 ← seed_engine.large.mul i factor
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [outside_tables::draw::double]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.double_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (factor : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.double_loop.body factor iter1 out1)
    (iter, out)

/-- [outside_tables::draw::double]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.double
  (out : alloc.vec.Vec Std.U64) (factor : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := alloc.vec.Vec.len out
  draw.double_loop { start := 0#usize, «end» := i } out factor

/-- [outside_tables::draw::part]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.part_loop.body
  (keys : seed_engine.keys.Keys) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let i ← 1#u32 <<< u
    let i1 ← streams.phi i keys.me slot
    let out1 ← draw.double out i1
    ok (cont (iter1, out1))

/-- [outside_tables::draw::part]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.part_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (slot : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.part_loop.body keys slot iter1 out1)
    (iter, out)

/-- [outside_tables::draw::part]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.part
  (keys : seed_engine.keys.Keys) (slot : Std.Usize) (first : Std.Usize)
  («end» : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← «end» - first
  let i1 ← 1#usize <<< i
  let out := alloc.vec.Vec.with_capacity Std.U64 i1
  let out1 ← alloc.vec.Vec.push out 1#u64
  draw.part_loop { start := first, «end» } keys slot out1

/-- [outside_tables::draw::{outside_tables::draw::Over}::new]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Over.new
  (keys : seed_engine.keys.Keys) (slot : Std.Usize) : Result draw.Over := do
  let half ← keys.terms.n / 2#usize
  let v ← draw.part keys slot 0#usize half
  let v1 ← draw.part keys slot half keys.terms.n
  let oe ← frazil.sources.OverE.new keys slot
  ok { half, p := (Array.make 2#usize [ v, v1 ]), e := oe }

/-- [outside_tables::draw::overs]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.overs_loop.body
  (keys : seed_engine.keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec draw.Over) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.Over)) (alloc.vec.Vec draw.Over))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let o1 ← draw.Over.new keys s
    let out1 ← alloc.vec.Vec.push out o1
    ok (cont (iter1, out1))

/-- [outside_tables::draw::overs]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.overs_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (out : alloc.vec.Vec draw.Over) :
  Result (alloc.vec.Vec draw.Over)
  := do
  loop
    (fun (iter1, out1) => draw.overs_loop.body keys iter1 out1)
    (iter, out)

/-- [outside_tables::draw::overs]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.overs
  (keys : seed_engine.keys.Keys) (slots : Std.Usize) :
  Result (alloc.vec.Vec draw.Over)
  := do
  let out := alloc.vec.Vec.with_capacity draw.Over slots
  draw.overs_loop { start := 0#usize, «end» := slots } keys out

/-- [outside_tables::draw::{outside_tables::draw::Task}::new]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Task.new
  (keys : seed_engine.keys.Keys) (p : profile.Profile)
  (rid : Array Std.U8 64#usize) :
  Result draw.Task
  := do
  let s ← lift (Array.to_slice rid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil-outside/pieces") s1
  let p1 ← seed_engine.pieces.Pieces.new keys a
  let i ← profile.Profile.slots p
  let v ← draw.overs keys i
  let i1 ← seed_engine.large.P
  let m ← frazil.draw.Modulus.new i1
  let s2 ← frazil.profile.Profile.small p.inner
  let i2 ← frazil.profile.Profile.ring p.inner 0#usize
  let a1 ← profile.Profile.wires p
  let i3 ← Array.index_usize a1 0#usize
  let i4 ← draw.kit_words p
  let a2 := Array.repeat 256#usize 0#u64
  let a3 := Array.repeat 256#usize 0#u32
  ok
    {
      pieces := p1,
      «over» := v,
      big := m,
      e := s2,
      n := i2,
      strings := i3,
      each := i4,
      weights := a2,
      x := a3
    }

/-- [outside_tables::draw::{impl core::ops::drop::Drop for outside_tables::draw::Task}::drop]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Task.Insts.CoreOpsDropDrop.drop
  (self : draw.Task) : Result draw.Task := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.x
  ok { self with x := a }

/-- [outside_tables::draw::{outside_tables::draw::Sums}::new]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Sums.new (lens : Array Std.Usize 2#usize) : Result draw.Sums := do
  let i ← Array.index_usize lens 0#usize
  let v ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i
  let i1 ← Array.index_usize lens 1#usize
  let i2 ← 128#usize * i1
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  ok { p := v, k := v1 }

/-- [outside_tables::draw::{impl core::ops::drop::Drop for outside_tables::draw::Sums}::drop]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Sums.Insts.CoreOpsDropDrop.drop
  (self : draw.Sums) : Result draw.Sums := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.p
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.k
  ok { p := v, k := v1 }

/-- [outside_tables::draw::KITS]
    Source: 'outside-tables/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.draw.KITS : Result (Std.Usize × Std.Usize) := do
  let i ← 1#usize <<< 30#i32
  ok (i, 128#usize)

/-- [outside_tables::draw::{outside_tables::draw::Slot}::new]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Slot.new_loop0.body
  (slot : Std.Usize) (slots : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some i =>
    let i1 ← slots * i
    let i2 ← i1 + slot
    let i3 ← 64#usize * i2
    let runs1 ← alloc.vec.Vec.push runs (i3, 64#usize)
    ok (cont (iter1, runs1))

/-- [outside_tables::draw::{outside_tables::draw::Slot}::new]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Slot.new_loop0
  (iter : core.ops.range.Range Std.Usize) (slot : Std.Usize)
  (slots : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, runs1) => draw.Slot.new_loop0.body slot slots iter1 runs1)
    (iter, runs)

/-- [outside_tables::draw::{outside_tables::draw::Slot}::new]: loop body 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.Slot.new_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (slot : Std.Usize) (slots : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (sums : alloc.vec.Vec draw.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec draw.Sums)) ((alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec draw.Sums)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (runs, sums))
  | some i5 =>
    let (i6, _) ← draw.KITS
    let (_, i7) ← draw.KITS
    let i8 ← slots * i5
    let i9 ← i8 + slot
    let i10 ← i7 * i9
    let i11 ← i6 + i10
    let i12 ← each / 2#usize
    let runs1 ← alloc.vec.Vec.push runs (i11, i12)
    let a1 ←
      profile.Profile.wires
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        }
    let s ← draw.Sums.new a1
    let sums1 ← alloc.vec.Vec.push sums s
    ok (cont (iter1, runs1, sums1))

/-- [outside_tables::draw::{outside_tables::draw::Slot}::new]: loop 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.Slot.new_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (slot : Std.Usize)
  (slots : Std.Usize) (each : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (sums : alloc.vec.Vec draw.Sums) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec draw.Sums))
  := do
  loop
    (fun (iter1, runs1, sums1) => draw.Slot.new_loop1.body i i1 i2 i3 p a i4
      slot slots each iter1 runs1 sums1)
    (iter, runs, sums)

/-- [outside_tables::draw::{outside_tables::draw::Slot}::new]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Slot.new
  (keys : seed_engine.keys.Keys) (p : profile.Profile) (order1 : order.Order)
  (slot : Std.Usize) :
  Result draw.Slot
  := do
  let slots ← profile.Profile.slots p
  let s ← frazil.profile.Profile.small p.inner
  let each ← draw.kit_words p
  let i ← Array.index_usize order1.counts 0#usize
  let here ← frazil.items.in_slot i slots slot
  let i1 ← Array.index_usize order1.counts 1#usize
  let kits ← i1 / slots
  let runs ←
    draw.Slot.new_loop0 { start := 0#usize, «end» := here } slot slots
      (alloc.vec.Vec.new (Std.Usize × Std.Usize))
  let (runs1, sums) ←
    draw.Slot.new_loop1 { start := 0#usize, «end» := kits } p.m p.h p.n 
      p.t p.inner p.makers p.digits slot slots each runs (alloc.vec.Vec.new
      draw.Sums)
  let i2 ← here * s.m
  let i3 ← i2 * 256#usize
  let planes ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
  let i4 ← here * 256#usize
  let long ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i4
  let i5 ← s.m * kits
  let scaled ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i5
  let i6 ← 128#usize * here
  let i7 ← each * kits
  let i8 ← i6 + i7
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i8
  let or ← frazil.draw.OverRing.new keys slot
  ok { ring := or, here, runs := runs1, planes, long, sums, scaled, words }

/-- [outside_tables::draw::{impl core::ops::drop::Drop for outside_tables::draw::Slot}::drop]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.Slot.Insts.CoreOpsDropDrop.drop
  (self : draw.Slot) : Result draw.Slot := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.planes
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.long
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.scaled
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.words
  ok { self with planes := v, long := v1, scaled := v2, words := v3 }

/-- [outside_tables::draw::batch]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.batch_loop.body
  (keys : seed_engine.keys.Keys) (p : profile.Profile)
  (a : Array Std.Usize 3#usize) (b : Bool) (i : Std.Usize) (i1 : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (task : draw.Task) (out : draw.Drawn)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Task ×
    draw.Drawn) draw.Drawn)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let slot ←
      draw.Slot.new keys p
        { counts := a, short := b, turn := i, signers := i1 } s
    let (task1, _, out1) ← draw.Task.slot task s slot out
    ok (cont (iter1, task1, out1))

/-- [outside_tables::draw::batch]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.batch_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (p : profile.Profile) (a : Array Std.Usize 3#usize) (b : Bool)
  (i : Std.Usize) (i1 : Std.U64) (task : draw.Task) (out : draw.Drawn) :
  Result draw.Drawn
  := do
  loop
    (fun (iter1, task1, out1) => draw.batch_loop.body keys p a b i i1 iter1
      task1 out1)
    (iter, task, out)

/-- [outside_tables::draw::batch]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.batch
  (keys : seed_engine.keys.Keys) (p : profile.Profile) (order1 : order.Order)
  (rid : Array Std.U8 64#usize) (without : Std.U64) :
  Result draw.Drawn
  := do
  let task ← draw.Task.new keys p rid
  let out ← draw.Drawn.Insts.CoreDefaultDefault.default
  let i ← Array.index_usize order1.counts 0#usize
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64)
      (alloc.vec.Vec.new Std.U64) i
  let b ← forms.Both.Insts.CoreDefaultDefault.default
  let i1 ← Array.index_usize order1.counts 1#usize
  let v1 ← alloc.vec.from_elem forms.Both.Insts.CoreCloneClone b i1
  let i2 ← profile.Profile.slots p
  let out1 ←
    draw.batch_loop { start := 0#usize, «end» := i2 } keys p order1.counts
      order1.short order1.turn order1.signers task
      { out with u := v, wires := v1 }
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1.wires)
  let s1 ← draw.loosen p s without
  let v2 := deref_mut_back s1
  ok { out1 with wires := v2 }

/-- [outside_tables::draw::_]
    Source: 'outside-tables/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.draw._ : Result Unit := do
  let i ← draw.LONG
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← i1 + 1#u128
  let i3 ← core.num.U128.MAX / i2
  let i4 ← lift (UScalar.cast .U128 core.num.U64.MAX)
  let i5 ← seed_engine.large.P
  let i6 ← lift (UScalar.cast .U128 i5)
  let i7 ← i4 * i6
  massert (i3 > i7)

/-- Trait implementation: [outside_tables::draw::{impl core::ops::drop::Drop for outside_tables::draw::Sums}]
    Source: 'outside-tables/src/draw.rs' -/
@[reducible]
def _root_.outside_tables.draw.Sums.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Sums := {
  drop := draw.Sums.Insts.CoreOpsDropDrop.drop
}

/-- [outside_tables::draw::add_locks]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.add_locks_loop.body
  («over» : Slice draw.Over) (set : Std.U32) (x : Slice Std.U64) (folds : Bool)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice draw.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice draw.Sums))
    (Slice draw.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some s =>
    let (s1, index_mut_back) ← Slice.index_mut_usize sums s
    let (s2, s3) ← core.slice.Slice.split_at x 4#usize
    let o1 ← Slice.index_usize «over» s
    let p ← draw.Over.of o1 set
    let s4 ← draw.Sums.add s1 (s2, s3) p folds
    let s5 := index_mut_back s4
    ok (cont (iter1, s5))

/-- [outside_tables::draw::add_locks]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.add_locks_loop
  (iter : core.ops.range.Range Std.Usize) («over» : Slice draw.Over)
  (set : Std.U32) (x : Slice Std.U64) (folds : Bool) (sums : Slice draw.Sums) :
  Result (Slice draw.Sums)
  := do
  loop
    (fun (iter1, sums1) => draw.add_locks_loop.body «over» set x folds iter1
      sums1)
    (iter, sums)

/-- [outside_tables::draw::add_locks]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.add_locks
  («over» : Slice draw.Over) (set : Std.U32) (x : Slice Std.U64) (folds : Bool)
  (sums : Slice draw.Sums) :
  Result (Slice draw.Sums)
  := do
  let i := Slice.len sums
  draw.add_locks_loop { start := 0#usize, «end» := i } «over» set x folds sums

/-- [outside_tables::draw::locks]: loop body 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.locks_loop0.body
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec draw.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.Sums)) (alloc.vec.Vec draw.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some _ =>
    let s ← draw.Sums.new (Array.make 2#usize [ 4#usize, 1#usize ])
    let sums1 ← alloc.vec.Vec.push sums s
    ok (cont (iter1, sums1))

/-- [outside_tables::draw::locks]: loop 0:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.locks_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec draw.Sums) :
  Result (alloc.vec.Vec draw.Sums)
  := do
  loop
    (fun (iter1, sums1) => draw.locks_loop0.body iter1 sums1)
    (iter, sums)

/-- [outside_tables::draw::locks]: loop body 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.locks_loop1.body
  («over» : alloc.vec.Vec draw.Over) (iter : core.ops.range.Range Std.Usize)
  (pieces : seed_engine.pieces.Pieces) (sums : alloc.vec.Vec draw.Sums)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.pieces.Pieces × (alloc.vec.Vec draw.Sums) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec draw.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some «at» =>
    let s ← seed_engine.pieces.Pieces.impl.sets pieces
    let set ← Slice.index_usize s «at»
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ (0#usize, 4#usize) ]))
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) x
    let (pieces1, v1) ← seed_engine.pieces.Pieces.read pieces «at» s1 v
    let x1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) x1
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) v2 { «end» := 4#usize }
    let i ← seed_engine.large.ROOM
    let s3 ← frazil.sources.mend pieces1 «at» 0#usize s2 i
    let s4 := alloc.vec.Vec.deref «over»
    let v3 := index_mut_back s3
    let x2 := deref_mut_back1 v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) x2
    let s5 := alloc.vec.Vec.deref v4
    let i1 ← «at» + 1#usize
    let i2 ← draw.SPAN
    let b ← core.num.Usize.is_multiple_of i1 i2
    let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sums)
    let s7 ← draw.add_locks s4 set s5 b s6
    let sums1 := deref_mut_back2 s7
    ok (cont (iter1, pieces1, sums1, x2))

/-- [outside_tables::draw::locks]: loop 1:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.locks_loop1
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  («over» : alloc.vec.Vec draw.Over) (sums : alloc.vec.Vec draw.Sums)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec draw.Sums)
  := do
  loop
    (fun (iter1, pieces1, sums1, x1) => draw.locks_loop1.body «over» iter1
      pieces1 sums1 x1)
    (iter, pieces, sums, x)

/-- [outside_tables::draw::locks]: loop body 2:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop_body]
def _root_.outside_tables.draw.locks_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize)
  (l : seed_engine.keys.Long) (i2 : Std.Usize) (sums : alloc.vec.Vec draw.Sums)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    forms.Both)) (alloc.vec.Vec forms.Both))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.Sums)
        sums s
    let s2 ←
      seed_engine.keys.Terms.small
        { n := i, f := i1, holders := a, long := l, slots := i2 }
    let b ← draw.Sums.finish s1 s2
    let out1 ← alloc.vec.Vec.push out b
    ok (cont (iter1, out1))

/-- [outside_tables::draw::locks]: loop 2:
    Source: 'outside-tables/src/draw.rs' -/
@[rust_loop]
def _root_.outside_tables.draw.locks_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long) (i2 : Std.Usize)
  (sums : alloc.vec.Vec draw.Sums) (out : alloc.vec.Vec forms.Both) :
  Result (alloc.vec.Vec forms.Both)
  := do
  loop
    (fun (iter1, out1) => draw.locks_loop2.body i i1 a l i2 sums iter1 out1)
    (iter, out)

/-- [outside_tables::draw::locks]:
    Source: 'outside-tables/src/draw.rs' -/
def _root_.outside_tables.draw.locks
  (keys : seed_engine.keys.Keys) (kid : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec forms.Both)
  := do
  let s ← lift (Array.to_slice kid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil-outside/lock") s1
  let pieces ← seed_engine.pieces.Pieces.new keys a
  let «over» ← draw.overs keys keys.terms.slots
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 8#usize
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let sums ←
    draw.locks_loop0 { start := 0#usize, «end» := keys.terms.slots }
      (alloc.vec.Vec.new draw.Sums)
  let s2 ← seed_engine.pieces.Pieces.impl.sets pieces
  let i := Slice.len s2
  let sums1 ←
    draw.locks_loop1 { start := 0#usize, «end» := i } pieces «over» sums x
  let i1 := alloc.vec.Vec.len sums1
  let out := alloc.vec.Vec.with_capacity forms.Both i1
  let i2 := alloc.vec.Vec.len sums1
  draw.locks_loop2 { start := 0#usize, «end» := i2 } keys.terms.n keys.terms.f
    keys.terms.holders keys.terms.long keys.terms.slots sums1 out

/-- Trait implementation: [outside_tables::draw::{impl core::default::Default for outside_tables::draw::Drawn}]
    Source: 'outside-tables/src/draw.rs' -/
@[reducible]
def _root_.outside_tables.draw.Drawn.Insts.CoreDefaultDefault : core.default.Default draw.Drawn := {
  default := draw.Drawn.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [outside_tables::draw::{impl core::ops::drop::Drop for outside_tables::draw::Drawn}]
    Source: 'outside-tables/src/draw.rs' -/
@[reducible]
def _root_.outside_tables.draw.Drawn.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Drawn := {
  drop := draw.Drawn.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [outside_tables::draw::{impl core::ops::drop::Drop for outside_tables::draw::Slot}]
    Source: 'outside-tables/src/draw.rs' -/
@[reducible]
def _root_.outside_tables.draw.Slot.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Slot := {
  drop := draw.Slot.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [outside_tables::draw::{impl core::ops::drop::Drop for outside_tables::draw::Task}]
    Source: 'outside-tables/src/draw.rs' -/
@[reducible]
def _root_.outside_tables.draw.Task.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Task := {
  drop := draw.Task.Insts.CoreOpsDropDrop.drop
}

end outside_tables
