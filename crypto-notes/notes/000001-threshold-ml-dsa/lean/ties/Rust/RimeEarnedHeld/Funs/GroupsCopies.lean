-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
import Rust.RimeEarnedHeld.Funs.GroupsClass
import Rust.RimeEarnedHeld.Funs.GroupsDraw
import Rust.RimeEarnedHeld.Funs.GroupsSets
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Seeds}::blank]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Seeds.blank
  («class» : groups.class.Class) : Result groups.copies.Seeds := do
  let a := Array.repeat 32#usize 0#u8
  let w ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 := Array.repeat 32#usize 0#u8
  let i ← groups.class.Class.seeds «class»
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a1
      i
  let w1 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  ok { own := w, shared := w1 }

/-- [rime_earned::groups::copies::named]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.named (set : Std.U32) : Result (Array Std.U8 8#usize) := do
  let i ← lift (core.convert.num.FromU64U32.from set)
  ok (core.num.U64.to_le_bytes i)

/-- [rime_earned::groups::copies::sample]: loop body 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.copies.sample_loop.body
  (iter : core.ops.range.Range Std.Usize) (d : groups.draw.Draw)
  (v : alloc.vec.Vec (Array Std.U8 136#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × groups.draw.Draw ×
    (alloc.vec.Vec (Array Std.U8 136#usize))) (alloc.vec.Vec (Array Std.U8
    136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 136#usize)) v b
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (d1, s1) ← groups.draw.Draw.fill d s
    let a1 := to_slice_mut_back s1
    let v1 := index_mut_back a1
    ok (cont (iter1, d1, v1))

/-- [rime_earned::groups::copies::sample]: loop 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.copies.sample_loop
  (iter : core.ops.range.Range Std.Usize) (d : groups.draw.Draw)
  (v : alloc.vec.Vec (Array Std.U8 136#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, d1, v1) => groups.copies.sample_loop.body iter1 d1 v1)
    (iter, d, v)

/-- [rime_earned::groups::copies::sample]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.sample
  (shape : gauss.Shape) (l : Std.Usize) (d : groups.draw.Draw)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let a := Array.repeat 136#usize 0#u8
  let i ← gauss.Shape.blocks shape
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      i
  let blocks ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := alloc.vec.Vec.len blocks
  let v1 ← groups.copies.sample_loop { start := 0#usize, «end» := i1 } d blocks
  let a1 := Array.repeat 256#usize 0#i32
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 l
  let one ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v2
  let a2 := Array.repeat 256#usize 0#i32
  let i2 := Slice.len out
  let i3 ← i2 - l
  let v3 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a2 i3
  let two ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v3
  let s := alloc.vec.Vec.deref v1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut one)
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut two)
  let (good, s3, s4) ← gauss.Shape.sample shape s s1 s2
  let (s5, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.I32 256#usize))
      out { «end» := l }
  let v4 := deref_mut_back s3
  let s6 := alloc.vec.Vec.deref v4
  let s7 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 256#usize
      core.marker.CopyI32) s5 s6
  let out1 := index_mut_back s7
  let (s8, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I32
      256#usize)) out1 { start := l }
  let v5 := deref_mut_back1 s4
  let s9 := alloc.vec.Vec.deref v5
  let s10 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 256#usize
      core.marker.CopyI32) s8 s9
  let b ← ct.open core.core.marker.CopyBool good
  let out2 := index_mut_back1 s10
  ok (b, out2)

/-- [rime_earned::groups::copies::add]: loop body 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.copies.add_loop.body
  (x : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize sum i
    let i2 ← Array.index_usize a i1
    let i3 ← p / 256#usize
    let i4 ← p % 256#usize
    let a1 ← Slice.index_usize x i3
    let i5 ← Array.index_usize a1 i4
    let i6 ← lift (core.num.I32.wrapping_add i2 i5)
    let i7 ← p / 256#usize
    let i8 ← p % 256#usize
    let (a2, index_mut_back) ← Slice.index_mut_usize sum i7
    let a3 ← Array.update a2 i8 i6
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_earned::groups::copies::add]: loop 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.copies.add_loop
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize)) (x : Slice (Array Std.I32 256#usize))
  :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => groups.copies.add_loop.body x iter1 sum1)
    (iter, sum)

/-- [rime_earned::groups::copies::add]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.add
  (sum : Slice (Array Std.I32 256#usize)) (x : Slice (Array Std.I32 256#usize))
  :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len sum
  let i1 ← 256#usize * i
  groups.copies.add_loop { start := 0#usize, «end» := i1 } sum x

/-- [rime_earned::groups::copies::put_words]: loop body 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.copies.put_words_loop.body
  (x : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize x i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (IScalar.hcast .U32 i2)
    let a1 ← lift (core.num.U32.to_le_bytes i3)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::groups::copies::put_words]: loop 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.copies.put_words_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => groups.copies.put_words_loop.body x iter1 out1)
    (iter, out)

/-- [rime_earned::groups::copies::put_words]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.put_words
  (x : Slice (Array Std.I32 256#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  let i1 ← 256#usize * i
  groups.copies.put_words_loop { start := 0#usize, «end» := i1 } x out

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::new]: loop body 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.copies.Source.new_loop.body
  («class» : groups.class.Class) (iter : core.ops.range.Range Std.Usize)
  (shapes : alloc.vec.Vec gauss.Shape) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    gauss.Shape)) (alloc.vec.Vec gauss.Shape))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shapes)
  | some z =>
    let a ← groups.class.Class.steps «class» z
    let s ← groups.class.Class.shape «class» a
    let shapes1 ← alloc.vec.Vec.push shapes s
    ok (cont (iter1, shapes1))

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::new]: loop 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.copies.Source.new_loop
  (iter : core.ops.range.Range Std.Usize) («class» : groups.class.Class)
  (shapes : alloc.vec.Vec gauss.Shape) :
  Result (alloc.vec.Vec gauss.Shape)
  := do
  loop
    (fun (iter1, shapes1) => groups.copies.Source.new_loop.body «class» iter1
      shapes1)
    (iter, shapes)

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::new]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.new
  («class» : groups.class.Class) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) :
  Result groups.copies.Source
  := do
  let i ← groups.class.Class.m «class»
  let i1 ← i + 1#usize
  let shapes := alloc.vec.Vec.with_capacity gauss.Shape i1
  let i2 ← groups.class.Class.m «class»
  let i3 ← i2 + 1#usize
  let shapes1 ←
    groups.copies.Source.new_loop { start := 1#usize, «end» := i3 } «class»
      shapes
  let i4 ← groups.class.Class.m «class»
  let i5 ← 8#usize * i4
  let i6 ← groups.class.Class.m «class»
  let i7 ← i5 * i6
  let i8 ← lift (UScalar.cast .U64 i7)
  let i9 ← 2#u32 * groups.class.GRID
  let noise ← i8 <<< i9
  let s ←
    groups.class.Class.shape «class» (Array.make 2#usize [ noise, noise ])
  let shapes2 ← alloc.vec.Vec.push shapes1 s
  let c ← groups.class.Class.Insts.CoreCloneClone.clone «class»
  ok { «class» := c, sid, salt, shapes := shapes2 }

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::draws]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.draws
  (self : groups.copies.Source) (_z : Std.U32) : Result Bool := do
  ok true

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::common]: loop body 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.copies.Source.common_loop.body
  (seeds : groups.copies.Seeds) (group1 : Std.U32) (others : Std.U32)
  (more : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (held : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some x =>
    let v := seeds.shared
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) more
        x
    let i1 ← lift (group1 ||| i)
    let i2 ← lift (i1 &&& others)
    let i3 ← groups.sets.rank others i2
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i3
    let s ← lift (Array.to_slice a)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 held s
    ok (cont (iter1, v1))

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::common]: loop 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.copies.Source.common_loop
  (iter : core.ops.range.Range Std.Usize) (seeds : groups.copies.Seeds)
  (group1 : Std.U32) (others : Std.U32) (more : alloc.vec.Vec Std.U32)
  (held : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, held1) => groups.copies.Source.common_loop.body seeds group1
      others more iter1 held1)
    (iter, held)

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::common]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.common
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (group1 : Std.U32) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i1 ← groups.class.Class.n self.class
  let i2 ← groups.sets.all i1
  let i3 ← 1#u32 <<< i
  let others ← lift (i2 ^^^ i3)
  let i4 ← lift (~~~ group1)
  let i5 ← lift (others &&& i4)
  let i6 ← groups.class.Class.h self.class
  let i7 ← core.num.U32.count_ones group1
  let i8 ← lift (UScalar.cast .Usize i7)
  let i9 ← i6 - i8
  let more ← groups.sets.subsets i5 i9
  let i10 := alloc.vec.Vec.len more
  let i11 ← 32#usize * i10
  let v := alloc.vec.Vec.with_capacity Std.U8 i11
  let held ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i12 := alloc.vec.Vec.len more
  groups.copies.Source.common_loop { start := 0#usize, «end» := i12 } seeds
    group1 others more held

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::root]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.root
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (group1 : Std.U32) :
  Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 114#u8, 111#u8, 111#u8, 116#u8 ]))
  let i1 ← groups.draw.hx s
  let s1 ← lift (Array.to_slice self.sid)
  let i2 ← groups.draw.Input.part i1 s1
  let a ← groups.copies.named group1
  let s2 ← lift (Array.to_slice a)
  let x ← groups.draw.Input.part i2 s2
  let i3 ← 1#u32 <<< i
  if group1 = i3
  then
    let a1 := seeds.own
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let i4 ← groups.draw.Input.part x s3
    groups.draw.Input.secret 64#usize i4
  else
    let w ← groups.copies.Source.common self i seeds group1
    let s3 := alloc.vec.Vec.deref w
    let i4 ← groups.draw.Input.part x s3
    groups.draw.Input.secret 64#usize i4

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::copy]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.copy
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (z : Std.U32) (window : Std.U32) (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let root ← groups.copies.Source.root self i seeds window
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 99#u8, 111#u8, 112#u8, 121#u8 ]))
  let i1 ← groups.draw.hx s
  let s1 ← lift (Array.to_slice self.salt)
  let i2 ← groups.draw.Input.part i1 s1
  let a ← groups.copies.named z
  let s2 ← lift (Array.to_slice a)
  let i3 ← groups.draw.Input.part i2 s2
  let a1 ← groups.copies.named window
  let s3 ← lift (Array.to_slice a1)
  let i4 ← groups.draw.Input.part i3 s3
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) root ()
  let i5 ← groups.draw.Input.part i4 s4
  let d ← groups.draw.Input.stream i5
  let i6 ← core.num.U32.count_ones z
  let i7 ← lift (UScalar.cast .Usize i6)
  let i8 ← i7 - 1#usize
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      self.shapes i8
  let i9 ← groups.class.Class.l self.class
  let (b, out1) ← groups.copies.sample s5 i9 d out
  if b
  then let b1 ← groups.copies.Source.draws self z
       ok (b1, out1)
  else ok (false, out1)

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::part]: loop body 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.copies.Source.part_loop.body
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (lift1 : Std.U64)
  (inverse : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v1 i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let i3 ← p / 256#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v i3
    let i4 ← p % 256#usize
    let i5 ← Array.index_usize a1 i4
    let sum ← lift (core.num.I32.wrapping_add i2 i5)
    let i6 ← lift (core.convert.num.FromI64I32.from sum)
    let i7 ← lift (UScalar.hcast .I64 lift1)
    let i8 ← lift (core.num.I64.wrapping_add i6 i7)
    let x ← lift (IScalar.hcast .U64 i8)
    let i9 ← lift (core.convert.num.FromU128U64.from x)
    let i10 ← lift (core.num.U128.wrapping_mul i9 inverse)
    let i11 ← i10 >>> 64#i32
    let i12 ← lift (UScalar.hcast .I32 i11)
    let i13 ← 1#i32 <<< 22#i32
    let i14 ← lift (core.num.I32.wrapping_sub i12 i13)
    let i15 ← p / 256#usize
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) v1 i15
    let i16 ← p % 256#usize
    let a3 ← Array.update a2 i16 i14
    let v2 := index_mut_back a3
    ok (cont (iter1, v2))

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::part]: loop 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.copies.Source.part_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.I32 256#usize)) (lift1 : Std.U64)
  (inverse : Std.U128) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, v2) => groups.copies.Source.part_loop.body v1 lift1 inverse
      iter1 v2)
    (iter, v)

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::part]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.part
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (secret : Array Std.U8 64#usize) :
  Result (Option (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  let polys ← groups.class.Class.polys self.class
  let a := Array.repeat 256#usize 0#i32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      polys
  let own ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#i32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 polys
  let noise ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 101#u8, 110#u8, 116#u8, 114#u8, 101#u8 ]))
  let i1 ← groups.draw.hx s
  let s1 ← lift (Array.to_slice self.salt)
  let i2 ← groups.draw.Input.part i1 s1
  let i3 ← 1#u32 <<< i
  let a2 ← groups.copies.named i3
  let s2 ← lift (Array.to_slice a2)
  let i4 ← groups.draw.Input.part i2 s2
  let s3 ← lift (Array.to_slice secret)
  let i5 ← groups.draw.Input.part i4 s3
  let d ← groups.draw.Input.stream i5
  let i6 ← groups.class.Class.m self.class
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      self.shapes i6
  let i7 ← groups.class.Class.l self.class
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut noise)
  let (good, s6) ← groups.copies.sample s4 i7 d s5
  let i8 ← 1#u32 <<< i
  let i9 ← 1#u32 <<< i
  let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut own)
  let (b, s8) ← groups.copies.Source.copy self i seeds i8 i9 s7
  if b
  then
    if good
    then
      let i10 ← groups.class.Class.m self.class
      let i11 ← lift (UScalar.cast .U64 i10)
      let unit ← i11 <<< groups.class.GRID
      let i12 ← unit <<< 22#i32
      let i13 ← unit / 2#u64
      let lift1 ← i12 + i13
      let i14 ← 1#u128 <<< 64#i32
      let i15 ← lift (core.convert.num.FromU128U64.from unit)
      let inverse ← core.num.U128.div_ceil i14 i15
      let i16 ← 256#usize * polys
      let v2 := deref_mut_back1 s8
      let v3 := deref_mut_back s6
      let v4 ←
        groups.copies.Source.part_loop { start := 0#usize, «end» := i16 } v2 v3
          lift1 inverse
      ok (some v4)
    else ok none
  else ok none

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::add_first]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.add_first
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (j : Std.Usize) (z : Std.Usize) (sum : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i1 ← groups.class.Class.n self.class
  let i2 ← groups.class.Class.h self.class
  let o ← groups.sets.first_with i1 i2 z i j
  match o with
  | none => ok (true, sum)
  | some p =>
    let (set, window) := p
    let a := Array.repeat 256#usize 0#i32
    let i3 := Slice.len sum
    let v ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
        a i3
    let x ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes))) v
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let (good, s1) ← groups.copies.Source.copy self i seeds set window s
    let v1 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref v1
    let sum1 ← groups.copies.add sum s2
    ok (good, sum1)

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::sum]: loop body 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.copies.Source.sum_loop.body
  (c : groups.class.Class) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize)
  (seeds : groups.copies.Seeds) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool) ((capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some z =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (b, s1) ←
      groups.copies.Source.add_first
        { «class» := c, sid := a, salt := a1, shapes := v } i seeds j z s
    let v1 := deref_mut_back s1
    ok (cont (iter1, v1, good && b))

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::sum]: loop 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.copies.Source.sum_loop
  (iter : core.ops.range.Range Std.Usize) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (j : Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (good : Bool) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => groups.copies.Source.sum_loop.body c a a1 v i
      seeds j iter1 out1 good1)
    (iter, out, good)

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::sum]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.sum
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (j : Std.Usize) :
  Result (Option (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  let a := Array.repeat 256#usize 0#i32
  let i1 ← groups.class.Class.polys self.class
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i1
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  if i = j
  then
    let i2 ← 1#u32 <<< i
    let i3 ← 1#u32 <<< i
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (good, s1) ← groups.copies.Source.copy self i seeds i2 i3 s
    if good
    then let v1 := deref_mut_back s1
         ok (some v1)
    else ok none
  else
    let i2 ← groups.class.Class.m self.class
    let i3 ← i2 + 1#usize
    let (out1, good) ←
      groups.copies.Source.sum_loop { start := 2#usize, «end» := i3 }
        self.class self.sid self.salt self.shapes i seeds j out true
    if good
    then ok (some out1)
    else ok none

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::put_sum]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.put_sum
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (j : Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  let o ← groups.copies.Source.sum self i seeds j
  match o with
  | none => ok (false, all)
  | some x =>
    let s := alloc.vec.Vec.deref x
    let all1 ← groups.copies.put_words s all
    ok (true, all1)

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::put_sums]: loop body 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.copies.Source.put_sums_loop.body
  (c : groups.class.Class) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize)
  (seeds : groups.copies.Seeds) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) (Bool × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, all))
  | some j =>
    let (b, all1) ←
      groups.copies.Source.put_sum
        { «class» := c, sid := a, salt := a1, shapes := v } i seeds j all
    ok (cont (iter1, all1, good && b))

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::put_sums]: loop 0:
    Source: 'rime-earned/src/groups/copies.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.copies.Source.put_sums_loop
  (iter : core.ops.range.Range Std.Usize) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (all : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1, good1) => groups.copies.Source.put_sums_loop.body c a a1
      v i seeds iter1 all1 good1)
    (iter, all, good)

/-- [rime_earned::groups::copies::{rime_earned::groups::copies::Source}::put_sums]:
    Source: 'rime-earned/src/groups/copies.rs' -/
def _root_.rime_earned.groups.copies.Source.put_sums
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (all : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  let i1 ← groups.class.Class.n self.class
  groups.copies.Source.put_sums_loop { start := 0#usize, «end» := i1 }
    self.class self.sid self.salt self.shapes i seeds all true

end rime_earned
