-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingTrees.Types
import Rust.GlazeLastingTrees.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Range
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::trees::zeros]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.zeros
  (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  let v ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO count
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    zq.Zq.Insts.ZeroizeDefaultIsZeroes) v

/-- [glaze_lasting::trees::joined]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.joined_loop0_loop0.body
  {L : Std.Usize} (sums : Slice (Array Std.U64 L)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let i ← Array.index_usize s k
    let a ← Slice.index_usize sums k
    let i1 ← Array.index_usize a l
    let i2 ← lift (core.num.U64.wrapping_add i i1)
    let a1 ← Array.update s k i2
    ok (cont (iter1, a1))

/-- [glaze_lasting::trees::joined]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.joined_loop0_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) (s : Array Std.U64 5#usize) (k : Std.Usize)
  :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, s1) => trees.joined_loop0_loop0.body sums k iter1 s1)
    (iter, s)

/-- [glaze_lasting::trees::joined]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.joined_loop0.body
  {L : Std.Usize} (sums : Slice (Array Std.U64 L))
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k =>
    let s1 ← trees.joined_loop0_loop0 { start := 0#usize, «end» := L } sums s k
    ok (cont (iter1, s1))

/-- [glaze_lasting::trees::joined]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.joined_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) (s : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, s1) => trees.joined_loop0.body sums iter1 s1)
    (iter, s)

/-- [glaze_lasting::trees::joined]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.joined
  {L : Std.Usize} (sums : Slice (Array Std.U64 L)) : Result zq.Zq := do
  let s := Array.repeat 5#usize 0#u64
  let s1 ← trees.joined_loop0 { start := 0#usize, «end» := 5#usize } sums s
  let i ← Array.index_usize s1 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← Array.index_usize s1 1#usize
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< 32#i32
  let i5 ← lift (core.num.U128.wrapping_add i1 i4)
  let i6 ← Array.index_usize s1 2#usize
  let i7 ← lift (UScalar.cast .U128 i6)
  let i8 ← i7 <<< 64#i32
  let low ← lift (core.num.U128.wrapping_add i5 i8)
  let i9 ← Array.index_usize s1 3#usize
  let i10 ← Array.index_usize s1 4#usize
  let i11 ← i10 <<< 32#i32
  let high ← lift (core.num.U64.wrapping_add i9 i11)
  let i12 ← lift (high &&& 4294967295#u64)
  let i13 ← lift (UScalar.cast .U128 i12)
  let i14 ← i13 <<< 96#i32
  let (low1, carry) ← lift (core.num.U128.overflowing_add low i14)
  let i15 ← high >>> 32#i32
  let i16 ← lift (UScalar.cast_fromBool .U64 carry)
  let i17 ← lift (core.num.U64.wrapping_add i15 i16)
  zq.Zq.from_words low1 i17

/-- [glaze_lasting::trees::add]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.add_loop0_loop0.body
  {L : Std.Usize} (l : Std.Usize) (pieces : Array Std.U64 5#usize)
  (weight : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    L))) (Slice (Array Std.U64 L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let a ← Slice.index_usize sums k
    let i ← Array.index_usize a l
    let i1 ← Array.index_usize pieces k
    let i2 ← lift (core.num.U64.wrapping_add i i1)
    let (a1, index_mut_back) ← Slice.index_mut_usize sums k
    let a2 ← Array.update a1 l i2
    let i3 ← 5#usize + k
    let sums1 := index_mut_back a2
    let a3 ← Slice.index_usize sums1 i3
    let i4 ← Array.index_usize a3 l
    let i5 ← Array.index_usize pieces k
    let i6 ← lift (core.num.U64.wrapping_mul i5 weight)
    let i7 ← lift (core.num.U64.wrapping_add i4 i6)
    let i8 ← 5#usize + k
    let (a4, index_mut_back1) ← Slice.index_mut_usize sums1 i8
    let a5 ← Array.update a4 l i7
    let s := index_mut_back1 a5
    ok (cont (iter1, s))

/-- [glaze_lasting::trees::add]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.add_loop0_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) (l : Std.Usize)
  (pieces : Array Std.U64 5#usize) (weight : Std.U64) :
  Result (Slice (Array Std.U64 L))
  := do
  loop
    (fun (iter1, sums1) => trees.add_loop0_loop0.body l pieces weight iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting::trees::add]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.add_loop0.body
  {L : Std.Usize} (v : Array (Array Std.U64 L) 3#usize)
  (spare : Array (Array Std.U64 L) 3#usize) (x : Array Std.U64 L)
  (zero : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    L))) (Slice (Array Std.U64 L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let a ← Array.index_usize v 1#usize
    let i ← Array.index_usize a l
    let i1 ← lift (~~~ i)
    let a1 ← Array.index_usize v 2#usize
    let i2 ← Array.index_usize a1 l
    let i3 ← lift (i2 ^^^ 15#u64)
    let i4 ← lift (i1 ||| i3)
    let a2 ← Array.index_usize v 0#usize
    let i5 ← Array.index_usize a2 l
    let i6 ← lift (~~~ i5)
    let i7 ← i6 >>> 14#i32
    let high ← lift (i4 ||| i7)
    let i8 ← lift (core.num.U64.wrapping_sub high 1#u64)
    let i9 ← lift (~~~ high)
    let i10 ← lift (i8 &&& i9)
    let a3 ← Array.index_usize v 0#usize
    let i11 ← Array.index_usize a3 l
    let i12 ← lift (~~~ i11)
    let i13 ← lift (i12 &&& 16383#u64)
    let i14 ← lift (core.num.U64.wrapping_sub i13 zq.FOLD)
    let near ← lift (i10 &&& i14)
    let i15 ← near >>> 63#i32
    let i16 ← lift (i15 ^^^ zero)
    let «over» ← core.num.U64.wrapping_neg i16
    let a4 ← Array.index_usize v 0#usize
    let i17 ← Array.index_usize a4 l
    let a5 ← Array.index_usize v 0#usize
    let i18 ← Array.index_usize a5 l
    let a6 ← Array.index_usize spare 0#usize
    let i19 ← Array.index_usize a6 l
    let i20 ← lift (i18 ^^^ i19)
    let i21 ← lift («over» &&& i20)
    let a7 ← lift (i17 ^^^ i21)
    let a8 ← Array.index_usize v 1#usize
    let i22 ← Array.index_usize a8 l
    let a9 ← Array.index_usize v 1#usize
    let i23 ← Array.index_usize a9 l
    let a10 ← Array.index_usize spare 1#usize
    let i24 ← Array.index_usize a10 l
    let i25 ← lift (i23 ^^^ i24)
    let i26 ← lift («over» &&& i25)
    let b ← lift (i22 ^^^ i26)
    let a11 ← Array.index_usize v 2#usize
    let i27 ← Array.index_usize a11 l
    let a12 ← Array.index_usize v 2#usize
    let i28 ← Array.index_usize a12 l
    let a13 ← Array.index_usize spare 2#usize
    let i29 ← Array.index_usize a13 l
    let i30 ← lift (i28 ^^^ i29)
    let i31 ← lift («over» &&& i30)
    let c ← lift (i27 ^^^ i31)
    let i32 ← lift (a7 &&& 4294967295#u64)
    let i33 ← a7 >>> 32#i32
    let i34 ← lift (b &&& 4294967295#u64)
    let i35 ← b >>> 32#i32
    let i36 ← lift (c &&& 15#u64)
    let i37 ← Array.index_usize x l
    let weight ← lift (i37 &&& 65535#u64)
    let sums1 ←
      trees.add_loop0_loop0 { start := 0#usize, «end» := 5#usize } sums l
        (Array.make 5#usize [ i32, i33, i34, i35, i36 ]) weight
    ok (cont (iter1, sums1))

/-- [glaze_lasting::trees::add]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.add_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U64 L) 3#usize)
  (spare : Array (Array Std.U64 L) 3#usize) (x : Array Std.U64 L)
  (zero : Std.U64) (sums : Slice (Array Std.U64 L)) :
  Result (Slice (Array Std.U64 L))
  := do
  loop
    (fun (iter1, sums1) => trees.add_loop0.body v spare x zero iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::trees::add]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.add
  {L : Std.Usize} (sums : Slice (Array Std.U64 L))
  (v : Array (Array Std.U64 L) 3#usize)
  (spare : Array (Array Std.U64 L) 3#usize) (x : Array Std.U64 L)
  (zero : Std.U64) :
  Result (Slice (Array Std.U64 L))
  := do
  let (sums1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64 L)) sums
      { «end» := 10#usize }
  let sums2 ←
    trees.add_loop0 { start := 0#usize, «end» := L } v spare x zero sums1
  ok (index_mut_back sums2)

/-- [glaze_lasting::trees::value]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.value_loop.body
  {L : Std.Usize} (block : Array (Array Std.U64 L) 25#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (top : Array Std.U64 L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 L))
    (Array Std.U64 L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some l =>
    let a ← Array.index_usize block 16#usize
    let i ← Array.index_usize a l
    let i1 ← 4#usize * j
    let i2 ← i >>> i1
    let i3 ← lift (i2 &&& 15#u64)
    let a1 ← Array.update top l i3
    ok (cont (iter1, a1))

/-- [glaze_lasting::trees::value]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.value_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (block : Array (Array Std.U64 L) 25#usize) (j : Std.Usize)
  (top : Array Std.U64 L) :
  Result (Array Std.U64 L)
  := do
  loop
    (fun (iter1, top1) => trees.value_loop.body block j iter1 top1)
    (iter, top)

/-- [glaze_lasting::trees::value]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.value
  {L : Std.Usize} (block : Array (Array Std.U64 L) 25#usize) (j : Std.Usize) :
  Result (Array (Array Std.U64 L) 3#usize)
  := do
  let top := Array.repeat L 0#u64
  let top1 ← trees.value_loop { start := 0#usize, «end» := L } block j top
  let i ← 2#usize * j
  let a ← Array.index_usize block i
  let i1 ← 2#usize * j
  let i2 ← i1 + 1#usize
  let a1 ← Array.index_usize block i2
  ok (Array.make 3#usize [ a, a1, top1 ])

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::lanes]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.lanes
  (L : Std.Usize) (self : trees.Level) (w : Std.Usize) (p : Std.Usize) :
  Result (Array Std.U64 L)
  := do
  let out := Array.repeat L 0#u64
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.words
  let i ← w * self.size
  let i1 ← i + p
  let i2 ← w * self.size
  let i3 ← i2 + p
  let i4 ← i3 + L
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) v
      { start := i1, «end» := i4 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  ok (to_slice_mut_back s2)

/-- [glaze_lasting::trees::head]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.head
  (tree : Std.Usize) (level : Std.Usize) (index : Std.U64) :
  Result Std.U64
  := do
  let i ← lift (UScalar.cast .U64 tree)
  let i1 ← lift (UScalar.cast .U64 level)
  let i2 ← i1 <<< 8#i32
  let i3 ← lift (i ||| i2)
  let i4 ← index <<< 16#i32
  ok (i3 ||| i4)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::start]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.start_loop.body
  {L : Std.Usize} (self : trees.Level) (index : Array Std.U64 L)
  (iter : core.ops.range.Range Std.Usize) (heads : Array Std.U64 L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 L))
    (trees.Level × (Array Std.U64 L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, heads))
  | some l =>
    let i ← Array.index_usize index l
    let i1 ← trees.head self.tree self.level i
    let a ← Array.update heads l i1
    ok (cont (iter1, a))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::start]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.start_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (self : trees.Level)
  (index : Array Std.U64 L) (heads : Array Std.U64 L) :
  Result (trees.Level × (Array Std.U64 L))
  := do
  loop
    (fun (iter1, heads1) => trees.Level.start_loop.body self index iter1
      heads1)
    (iter, heads)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::start]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.start
  {L : Std.Usize} (self : trees.Level) (four : lanes.Sponges L)
  («prefix» : lanes.Prefix) (p : Std.Usize) :
  Result ((Array Std.U64 L) × (lanes.Sponges L))
  := do
  let index ← trees.Level.lanes L self 4#usize p
  let heads := Array.repeat L 0#u64
  let (self1, heads1) ←
    trees.Level.start_loop { start := 0#usize, «end» := L } self index heads
  let a ← trees.Level.lanes L self1 0#usize p
  let a1 ← trees.Level.lanes L self1 1#usize p
  let a2 ← trees.Level.lanes L self1 2#usize p
  let a3 ← trees.Level.lanes L self1 3#usize p
  let four1 ←
    lanes.Sponges.start four «prefix» heads1
      (Array.make 4#usize [ a, a1, a2, a3 ])
  ok (index, four1)

/-- [glaze_lasting::trees::add_leaves]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.add_leaves_loop0_loop0.body
  {L : Std.Usize} (zero : Std.U64) (x : Array Std.U64 L)
  (spare : Array (Array Std.U64 L) 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 L) 25#usize)
  (a1 : Array (Array Std.U64 L) 25#usize) (sums : Slice (Array Std.U64 L)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    L) 25#usize) × (Array (Array Std.U64 L) 25#usize) × (Slice (Array Std.U64
    L))) ((Array (Array Std.U64 L) 25#usize) × (Array (Array Std.U64 L)
    25#usize) × (Slice (Array Std.U64 L))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1, sums))
  | some i =>
    let i1 ← i % 8#usize
    let four ←
      if i1 = 0#usize
      then lanes.Sponges.next { state := a, between := a1 }
      else ok ({ state := a, between := a1 } : lanes.Sponges L)
    let i2 ← i - 1#usize
    let i3 ← 10#usize * i2
    let i4 ← 10#usize * i
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.U64 L)) sums
        { start := i3, «end» := i4 }
    let i5 ← i % 8#usize
    let a2 ← trees.value four.state i5
    let s1 ← trees.add s a2 spare x zero
    let sums1 := index_mut_back s1
    ok (cont (iter1, four.state, four.between, sums1))

/-- [glaze_lasting::trees::add_leaves]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.add_leaves_loop0_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 L) 25#usize)
  (a1 : Array (Array Std.U64 L) 25#usize) (sums : Slice (Array Std.U64 L))
  (zero : Std.U64) (x : Array Std.U64 L)
  (spare : Array (Array Std.U64 L) 3#usize) :
  Result ((Array (Array Std.U64 L) 25#usize) × (Array (Array Std.U64 L)
    25#usize) × (Slice (Array Std.U64 L)))
  := do
  loop
    (fun (iter1, a2, a3, sums1) => trees.add_leaves_loop0_loop0.body zero x
      spare iter1 a2 a3 sums1)
    (iter, a, a1, sums)

/-- [glaze_lasting::trees::add_leaves]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.add_leaves_loop0.body
  {L : Std.Usize} (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (label : lanes.Prefix) (n : Std.Usize) (count : Std.Usize) (zero : Std.U64)
  (four : lanes.Sponges L) (sums : Slice (Array Std.U64 L)) (p : Std.Usize) :
  Result (ControlFlow ((lanes.Sponges L) × (Slice (Array Std.U64 L)) ×
    Std.Usize) ((lanes.Sponges L) × (Slice (Array Std.U64 L))))
  := do
  if p < n
  then
    let (x, four1) ←
      trees.Level.start { tree := i, level := i1, size := i2, words := s } four
        label p
    let spare ← trees.value four1.state 0#usize
    let i3 ← count + 1#usize
    let (a, a1, sums1) ←
      trees.add_leaves_loop0_loop0 { start := 1#usize, «end» := i3 }
        four1.state four1.between sums zero x spare
    let p1 ← p + L
    ok (cont ({ state := a, between := a1 }, sums1, p1))
  else ok (done (four, sums))

/-- [glaze_lasting::trees::add_leaves]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.add_leaves_loop0
  {L : Std.Usize} (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (four : lanes.Sponges L) (label : lanes.Prefix)
  (sums : Slice (Array Std.U64 L)) (n : Std.Usize) (count : Std.Usize)
  (zero : Std.U64) (p : Std.Usize) :
  Result ((lanes.Sponges L) × (Slice (Array Std.U64 L)))
  := do
  loop
    (fun (four1, sums1, p1) => trees.add_leaves_loop0.body i i1 i2 s label n
      count zero four1 sums1 p1)
    (four, sums, p)

/-- [glaze_lasting::trees::add_leaves]: loop body 3:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.add_leaves_loop1_loop0.body
  {L : Std.Usize} (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    L))) (Slice (Array Std.U64 L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize sums k
    let a1 ← Array.update a l 0#u64
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [glaze_lasting::trees::add_leaves]: loop 3:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.add_leaves_loop1_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) (k : Std.Usize) :
  Result (Slice (Array Std.U64 L))
  := do
  loop
    (fun (iter1, sums1) => trees.add_leaves_loop1_loop0.body k iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::trees::add_leaves]: loop body 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.add_leaves_loop1.body
  {L : Std.Usize} (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    L))) (Slice (Array Std.U64 L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let sums1 ← trees.add_leaves_loop1_loop0 { start := n, «end» := L } sums k
    ok (cont (iter1, sums1))

/-- [glaze_lasting::trees::add_leaves]: loop 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.add_leaves_loop1
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) (n : Std.Usize) :
  Result (Slice (Array Std.U64 L))
  := do
  loop
    (fun (iter1, sums1) => trees.add_leaves_loop1.body n iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::trees::add_leaves]: loop body 4:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.add_leaves_loop2.body
  {L : Std.Usize} (sums : Slice (Array Std.U64 L))
  (iter : core.ops.range.Range Std.Usize) (plain : Slice zq.Zq)
  (weighted : Slice zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq) ×
    (Slice zq.Zq)) ((Slice zq.Zq) × (Slice zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plain, weighted))
  | some i =>
    let i1 ← 10#usize * i
    let i2 ← 10#usize * i
    let i3 ← i2 + 5#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U64 L)) sums { start := i1, «end» := i3 }
    let z ← trees.joined s
    let i4 ← 10#usize * i
    let i5 ← i4 + 5#usize
    let i6 ← 10#usize * i
    let i7 ← i6 + 10#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U64 L)) sums { start := i5, «end» := i7 }
    let z1 ← trees.joined s1
    let s2 ← Slice.update plain i z
    let s3 ← Slice.update weighted i z1
    ok (cont (iter1, s2, s3))

/-- [glaze_lasting::trees::add_leaves]: loop 4:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.add_leaves_loop2
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 L)) (plain : Slice zq.Zq)
  (weighted : Slice zq.Zq) :
  Result ((Slice zq.Zq) × (Slice zq.Zq))
  := do
  loop
    (fun (iter1, plain1, weighted1) => trees.add_leaves_loop2.body sums iter1
      plain1 weighted1)
    (iter, plain, weighted)

/-- [glaze_lasting::trees::add_leaves]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.add_leaves
  {L : Std.Usize} (level : trees.Level) (four : lanes.Sponges L)
  (label : lanes.Prefix) (sums : Slice (Array Std.U64 L)) (plain : Slice zq.Zq)
  (weighted : Slice zq.Zq) :
  Result ((lanes.Sponges L) × (Slice (Array Std.U64 L)) × (Slice zq.Zq) ×
    (Slice zq.Zq))
  := do
  let n ← 1#usize <<< level.level
  let count := Slice.len plain
  let zero ← core.hint.black_box 0#u64
  let a := Array.repeat L 0#u64
  let sums1 ←
    core.slice.Slice.fill (core.clone.CloneArray L core.clone.CloneU64) sums a
  let (four1, sums2) ←
    trees.add_leaves_loop0 level.tree level.level level.size level.words four
      label sums1 n count zero 0#usize
  let i := Slice.len sums2
  let sums3 ← trees.add_leaves_loop1 { start := 0#usize, «end» := i } sums2 n
  let (plain1, weighted1) ←
    trees.add_leaves_loop2 { start := 0#usize, «end» := count } sums3 plain
      weighted
  ok (four1, sums3, plain1, weighted1)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::grow]: loop body 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.grow_loop0_loop0_loop0.body
  {L : Std.Usize} (four : lanes.Sponges L) (turn : Std.U64) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (halves : Array (Array (Array Std.U64 L) 5#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U64 L) 5#usize) 2#usize)) ((lanes.Sponges L) × (Array (Array (Array
    Std.U64 L) 5#usize) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, halves))
  | some w =>
    let a ← Array.index_usize four.state w
    let i ← Array.index_usize a l
    let i1 ← 4#usize + w
    let a1 ← Array.index_usize four.state i1
    let i2 ← Array.index_usize a1 l
    let i3 ← lift (i ^^^ i2)
    let swap ← lift (i3 &&& turn)
    let a2 ← Array.index_usize four.state w
    let i4 ← Array.index_usize a2 l
    let i5 ← lift (i4 ^^^ swap)
    let i6 ← 4#usize + w
    let a3 ← Array.index_usize four.state i6
    let i7 ← Array.index_usize a3 l
    let i8 ← lift (i7 ^^^ swap)
    let a4 ← Array.index_usize halves 0#usize
    let _ ← Array.index_usize a4 w
    let (a5, index_mut_back) ← Array.index_mut_usize halves 0#usize
    let (a6, index_mut_back1) ← Array.index_mut_usize a5 w
    let a7 ← Array.update a6 l i5
    let a8 := index_mut_back1 a7
    let halves1 := index_mut_back a8
    let a9 ← Array.index_usize halves1 1#usize
    let _ ← Array.index_usize a9 w
    let (a10, index_mut_back2) ← Array.index_mut_usize halves1 1#usize
    let (a11, index_mut_back3) ← Array.index_mut_usize a10 w
    let a12 ← Array.update a11 l i8
    let a13 := index_mut_back3 a12
    let a14 := index_mut_back2 a13
    ok (cont (iter1, a14))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::grow]: loop 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.grow_loop0_loop0_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (four : lanes.Sponges L) (turn : Std.U64)
  (halves : Array (Array (Array Std.U64 L) 5#usize) 2#usize) (l : Std.Usize) :
  Result ((lanes.Sponges L) × (Array (Array (Array Std.U64 L) 5#usize)
    2#usize))
  := do
  loop
    (fun (iter1, halves1) => trees.Level.grow_loop0_loop0_loop0.body four turn
      l iter1 halves1)
    (iter, halves)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::grow]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.grow_loop0_loop0.body
  {L : Std.Usize} (bit : Std.U64) (turn : Std.U64) (index : Array Std.U64 L)
  (iter : core.ops.range.Range Std.Usize) (four : lanes.Sponges L)
  (halves : Array (Array (Array Std.U64 L) 5#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lanes.Sponges L) ×
    (Array (Array (Array Std.U64 L) 5#usize) 2#usize)) ((lanes.Sponges L) ×
    (Array (Array (Array Std.U64 L) 5#usize) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, halves))
  | some l =>
    let (four1, halves1) ←
      trees.Level.grow_loop0_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        four turn halves l
    let i ← Array.index_usize index l
    let i1 ← i <<< 1#i32
    let i2 ← lift (i1 ||| bit)
    let i3 ← Array.index_usize index l
    let i4 ← i3 <<< 1#i32
    let i5 ← lift (bit ^^^ 1#u64)
    let i6 ← lift (i4 ||| i5)
    let a ← Array.index_usize halves1 0#usize
    let _ ← Array.index_usize a 4#usize
    let (a1, index_mut_back) ← Array.index_mut_usize halves1 0#usize
    let (a2, index_mut_back1) ← Array.index_mut_usize a1 4#usize
    let a3 ← Array.update a2 l i2
    let a4 := index_mut_back1 a3
    let halves2 := index_mut_back a4
    let a5 ← Array.index_usize halves2 1#usize
    let _ ← Array.index_usize a5 4#usize
    let (a6, index_mut_back2) ← Array.index_mut_usize halves2 1#usize
    let (a7, index_mut_back3) ← Array.index_mut_usize a6 4#usize
    let a8 ← Array.update a7 l i6
    let a9 := index_mut_back3 a8
    let a10 := index_mut_back2 a9
    ok (cont (iter1, four1, a10))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::grow]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.grow_loop0_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (four : lanes.Sponges L) (bit : Std.U64) (turn : Std.U64)
  (index : Array Std.U64 L)
  (halves : Array (Array (Array Std.U64 L) 5#usize) 2#usize) :
  Result ((lanes.Sponges L) × (Array (Array (Array Std.U64 L) 5#usize)
    2#usize))
  := do
  loop
    (fun (iter1, four1, halves1) => trees.Level.grow_loop0_loop0.body bit turn
      index iter1 four1 halves1)
    (iter, four, halves)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::grow]: loop body 3:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.grow_loop0_loop1.body
  {L : Std.Usize} (size : Std.Usize) (n : Std.Usize) (p : Std.Usize)
  (halves : Array (Array (Array Std.U64 L) 5#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some w =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s
    let i ← w * size
    let i1 ← i + p
    let i2 ← w * size
    let i3 ← i2 + p
    let i4 ← i3 + L
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i1, «end» := i4 }
    let a ← Array.index_usize halves 0#usize
    let a1 ← Array.index_usize a w
    let s2 ← lift (Array.to_slice a1)
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
    let v1 := index_mut_back s3
    let s4 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s4
    let i5 ← w * size
    let i6 ← i5 + p
    let i7 ← i6 + n
    let i8 ← w * size
    let i9 ← i8 + p
    let i10 ← i9 + n
    let i11 ← i10 + L
    let (s5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v2 { start := i7, «end» := i11 }
    let a2 ← Array.index_usize halves 1#usize
    let a3 ← Array.index_usize a2 w
    let s6 ← lift (Array.to_slice a3)
    let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s5 s6
    let v3 := index_mut_back1 s7
    let s8 := deref_mut_back1 v3
    ok (cont (iter1, s8))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::grow]: loop 3:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.grow_loop0_loop1
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (n : Std.Usize)
  (p : Std.Usize) (halves : Array (Array (Array Std.U64 L) 5#usize) 2#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1) => trees.Level.grow_loop0_loop1.body size n p halves iter1
      s1)
    (iter, s)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::grow]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.grow_loop0.body
  {L : Std.Usize} (i : Std.Usize) (i1 : Std.Usize) (size : Std.Usize)
  (names : trees.Names) (bit : Std.U64) (n : Std.Usize) (turn : Std.U64)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (four : lanes.Sponges L) (p : Std.Usize) :
  Result (ControlFlow ((moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) ×
    (lanes.Sponges L) × Std.Usize) ((moulin_core.secret.Secret (alloc.vec.Vec
    Std.U64)) × (lanes.Sponges L)))
  := do
  if p < n
  then
    let (index, four1) ←
      trees.Level.start { tree := i, level := i1, size, words := s } four
        names.node p
    let a := Array.repeat L 0#u64
    let a1 := Array.repeat 5#usize a
    let halves := Array.repeat 2#usize a1
    let (four2, halves1) ←
      trees.Level.grow_loop0_loop0 { start := 0#usize, «end» := L } four1 bit
        turn index halves
    let s1 ←
      trees.Level.grow_loop0_loop1 { start := 0#usize, «end» := 5#usize } size
        s n p halves1
    let p1 ← p + L
    ok (cont (s1, four2, p1))
  else ok (done (s, four))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::grow]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.grow_loop0
  {L : Std.Usize} (i : Std.Usize) (i1 : Std.Usize) (size : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (four : lanes.Sponges L) (names : trees.Names) (bit : Std.U64)
  (n : Std.Usize) (turn : Std.U64) (p : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) × (lanes.Sponges
    L))
  := do
  loop
    (fun (s1, four1, p1) => trees.Level.grow_loop0.body i i1 size names bit n
      turn s1 four1 p1)
    (s, four, p)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::grow]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.grow
  {L : Std.Usize} (self : trees.Level) (four : lanes.Sponges L)
  (names : trees.Names) (bit : Std.U64) :
  Result (trees.Level × (lanes.Sponges L))
  := do
  let n ← 1#usize <<< self.level
  let i ← core.num.U64.wrapping_neg bit
  let turn ← core.hint.black_box i
  let (s, four1) ←
    trees.Level.grow_loop0 self.tree self.level self.size self.words four names
      bit n turn 0#usize
  let i1 ← self.level + 1#usize
  ok ({ self with level := i1, words := s }, four1)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::put]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.put_loop.body
  (place : Std.Usize) (node : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : trees.Level) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level)
    trees.Level)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some w =>
    let i ← lanes.word node w
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) self.words
    let i1 ← w * self.size
    let i2 ← i1 + place
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i2
    let v1 := index_mut_back i
    let s := deref_mut_back v1
    ok (cont (iter1, { self with words := s }))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::put]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.put_loop
  (iter : core.ops.range.Range Std.Usize) (self : trees.Level)
  (place : Std.Usize) (node : Slice Std.U8) :
  Result trees.Level
  := do
  loop
    (fun (iter1, self1) => trees.Level.put_loop.body place node iter1 self1)
    (iter, self)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::put]:
    Source: 'glaze/lasting/src/trees.rs' -/
@[reducible]
def _root_.glaze_lasting.trees.Level.put
  (self : trees.Level) (place : Std.Usize) (node : Slice Std.U8) :
  Result trees.Level
  := do
  trees.Level.put_loop { start := 0#usize, «end» := 4#usize } self place node

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::restart]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.restart
  (self : trees.Level) (tree : Std.Usize) (node : Slice Std.U8) :
  Result trees.Level
  := do
  let self1 ← trees.Level.put { self with tree, level := 0#usize } 0#usize node
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self1.words
  let i ← 4#usize * self1.size
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
  let v1 := index_mut_back 0#u64
  let s := deref_mut_back v1
  ok { self1 with words := s }

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::of_root]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.of_root_loop.body
  {L : Std.Usize} (names : trees.Names) (iter : core.ops.range.Range Std.Usize)
  (self : trees.Level) (four : lanes.Sponges L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level ×
    (lanes.Sponges L)) (trees.Level × (lanes.Sponges L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, four))
  | some _ =>
    let (self1, four1) ← trees.Level.grow self four names 0#u64
    ok (cont (iter1, self1, four1))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::of_root]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.of_root_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (self : trees.Level)
  (four : lanes.Sponges L) (names : trees.Names) :
  Result (trees.Level × (lanes.Sponges L))
  := do
  loop
    (fun (iter1, self1, four1) => trees.Level.of_root_loop.body names iter1
      self1 four1)
    (iter, self, four)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::of_root]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.of_root
  {L : Std.Usize} (self : trees.Level) (four : lanes.Sponges L)
  (names : trees.Names) (depth : Std.Usize) (tree : Std.Usize)
  (root : Slice Std.U8) :
  Result (trees.Level × (lanes.Sponges L))
  := do
  let self1 ← trees.Level.restart self tree root
  trees.Level.of_root_loop { start := 0#usize, «end» := depth } self1 four
    names

/-- [glaze_lasting::trees::ROOM]
    Source: 'glaze/lasting/src/trees.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.trees.ROOM : Std.Usize := 16#usize

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::new]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.new (depth : Std.Usize) : Result trees.Level := do
  let i ← 1#usize <<< depth
  let size ← if i < trees.ROOM
             then ok trees.ROOM
             else 1#usize <<< depth
  let i1 ← 5#usize * size
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  ok { tree := 0#usize, level := 0#usize, size, words := s }

/-- [glaze_lasting::trees::grower_sums_on]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.grower_sums_on_loop.body
  {L : Std.Usize} (names : trees.Names) (label : lanes.Prefix)
  (depth : Std.Usize) (roots : Slice (Array Std.U8 32#usize))
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (level : trees.Level) (four : lanes.Sponges L)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 L)))
  (u : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (tags : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level ×
    (lanes.Sponges L) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 L))) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    ((moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (u, tags))
  | some c =>
    let a ← Slice.index_usize roots c
    let s ← lift (Array.to_slice a)
    let (level1, four1) ← trees.Level.of_root level four names depth c s
    let i ← c * count
    let i1 ← c + 1#usize
    let i2 ← i1 * count
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize L
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) sums
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (v1, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) u
    let r ←
      core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize
        { start := i, «end» := i2 }
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        zq.Zq) v1 r
    let (v2, deref_mut_back3) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) tags
    let (s3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        zq.Zq) v2 { start := i, «end» := i2 }
    let (four2, s4, s5, s6) ← trees.add_leaves level1 four1 label s1 s2 s3
    let v3 := index_mut_back1 s6
    let tags1 := deref_mut_back3 v3
    let v4 := index_mut_back s5
    let u1 := deref_mut_back2 v4
    let v5 := deref_mut_back1 s4
    let sums1 := deref_mut_back v5
    ok (cont (iter1, level1, four2, sums1, u1, tags1))

/-- [glaze_lasting::trees::grower_sums_on]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.grower_sums_on_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (names : trees.Names)
  (label : lanes.Prefix) (depth : Std.Usize)
  (roots : Slice (Array Std.U8 32#usize)) (count : Std.Usize)
  (level : trees.Level) (four : lanes.Sponges L)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 L)))
  (u : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (tags : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  loop
    (fun (iter1, level1, four1, sums1, u1, tags1) =>
      trees.grower_sums_on_loop.body names label depth roots count iter1 level1
      four1 sums1 u1 tags1)
    (iter, level, four, sums, u, tags)

/-- [glaze_lasting::trees::grower_sums_on]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.grower_sums_on
  (L : Std.Usize) (names : trees.Names) (label : lanes.Prefix)
  (depth : Std.Usize) (roots : Slice (Array Std.U8 32#usize))
  (count : Std.Usize) :
  Result (Array (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) 2#usize)
  := do
  let level ← trees.Level.new depth
  let four ← lanes.Sponges.empty L
  let a := Array.repeat L 0#u64
  let i ← 10#usize * count
  let v ← alloc.vec.from_elem (core.clone.CloneArray L core.clone.CloneU64) a i
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize L (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len roots
  let i2 ← i1 * count
  let u ← trees.zeros i2
  let i3 := Slice.len roots
  let i4 ← i3 * count
  let tags ← trees.zeros i4
  let i5 := Slice.len roots
  let (u1, tags1) ←
    trees.grower_sums_on_loop { start := 0#usize, «end» := i5 } names label
      depth roots count level four sums u tags
  ok (Array.make 2#usize [ u1, tags1 ])

/-- [glaze_lasting::trees::grower_sums]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.grower_sums
  (names : trees.Names) (label : lanes.Prefix) (depth : Std.Usize)
  (roots : Slice (Array Std.U8 32#usize)) (count : Std.Usize) :
  Result (Array (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) 2#usize)
  := do
  trees.grower_sums_on 4#usize names label depth roots count

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::of_path]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.of_path_loop.body
  {L : Std.Usize} (names : trees.Names) (depth : Std.Usize) (tree : Std.Usize)
  (held : trees.Punctured) (iter : core.ops.range.Range Std.Usize)
  (self : trees.Level) (four : lanes.Sponges L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level ×
    (lanes.Sponges L)) (trees.Level × (lanes.Sponges L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, four))
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) held.digits
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v
        tree
    let i1 ← depth - 1#usize
    let i2 ← i1 - l
    let i3 ← i >>> i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (i4 &&& 1#u64)
    let (self1, four1) ← trees.Level.grow self four names i5
    let a := Array.repeat 32#usize 0#u8
    let s ← lift (Array.to_slice a)
    let self2 ← trees.Level.put self1 0#usize s
    let i6 ← 1#usize <<< l
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) held.paths
    let i7 ← depth * tree
    let i8 ← i7 + l
    let i9 ← 32#usize * i8
    let i10 ← depth * tree
    let i11 ← i10 + l
    let i12 ← i11 + 1#usize
    let i13 ← 32#usize * i12
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i9, «end» := i13 }
    let self3 ← trees.Level.put self2 i6 s1
    ok (cont (iter1, self3, four1))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::of_path]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.of_path_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (self : trees.Level)
  (four : lanes.Sponges L) (names : trees.Names) (depth : Std.Usize)
  (tree : Std.Usize) (held : trees.Punctured) :
  Result (trees.Level × (lanes.Sponges L))
  := do
  loop
    (fun (iter1, self1, four1) => trees.Level.of_path_loop.body names depth
      tree held iter1 self1 four1)
    (iter, self, four)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::of_path]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.of_path
  {L : Std.Usize} (self : trees.Level) (four : lanes.Sponges L)
  (names : trees.Names) (depth : Std.Usize) (tree : Std.Usize)
  (held : trees.Punctured) :
  Result (trees.Level × (lanes.Sponges L))
  := do
  let a := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice a)
  let self1 ← trees.Level.restart self tree s
  trees.Level.of_path_loop { start := 0#usize, «end» := depth } self1 four
    names depth tree held

/-- [glaze_lasting::trees::holder_sums_on]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.holder_sums_on_loop0_loop0.body
  (count : Std.Usize)
  (weighted : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (c : Std.Usize)
  (digit : zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let i ← c * count
    let i1 ← i + p
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v i1
    let z1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul digit z
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) weighted
    let z2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v1 p
    let z3 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z1 z2
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let i2 ← c * count
    let i3 ← i2 + p
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v2
        i3
    let v3 := index_mut_back z3
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [glaze_lasting::trees::holder_sums_on]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.holder_sums_on_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (weighted : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (c : Std.Usize)
  (digit : zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, out1) => trees.holder_sums_on_loop0_loop0.body count weighted
      c digit iter1 out1)
    (iter, out)

/-- [glaze_lasting::trees::holder_sums_on]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.holder_sums_on_loop0.body
  {L : Std.Usize} (names : trees.Names) (label : lanes.Prefix)
  (depth : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U16))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (level : trees.Level)
  (four : lanes.Sponges L)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 L)))
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (weighted : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level ×
    (lanes.Sponges L) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 L))) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (level1, four1) ←
      trees.Level.of_path level four names depth c { digits := s, paths := s1 }
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize L
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) sums
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (v1, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let i ← c * count
    let i1 ← c + 1#usize
    let i2 ← i1 * count
    let (s3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        zq.Zq) v1 { start := i, «end» := i2 }
    let (v2, deref_mut_back3) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) weighted
    let (s4, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut v2)
    let (four2, s5, s6, s7) ← trees.add_leaves level1 four1 label s2 s3 s4
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) s
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v3 c
    let i4 ← lift (UScalar.cast .U64 i3)
    let digit ← zq.Zq.from_u64 i4
    let v4 := deref_mut_back4 s7
    let weighted1 := deref_mut_back3 v4
    let v5 := index_mut_back s6
    let out1 := deref_mut_back2 v5
    let v6 := deref_mut_back1 s5
    let sums1 := deref_mut_back v6
    let out2 ←
      trees.holder_sums_on_loop0_loop0 { start := 0#usize, «end» := count }
        count out1 weighted1 c digit
    ok (cont (iter1, level1, four2, sums1, out2, weighted1))

/-- [glaze_lasting::trees::holder_sums_on]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.holder_sums_on_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize) (names : trees.Names)
  (label : lanes.Prefix) (depth : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U16))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (level : trees.Level) (four : lanes.Sponges L)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 L)))
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (weighted : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, level1, four1, sums1, out1, weighted1) =>
      trees.holder_sums_on_loop0.body names label depth s s1 count iter1 level1
      four1 sums1 out1 weighted1)
    (iter, level, four, sums, out, weighted)

/-- [glaze_lasting::trees::holder_sums_on]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.holder_sums_on
  (L : Std.Usize) (names : trees.Names) (label : lanes.Prefix)
  (depth : Std.Usize) (held : trees.Punctured) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  let level ← trees.Level.new depth
  let four ← lanes.Sponges.empty L
  let a := Array.repeat L 0#u64
  let i ← 10#usize * count
  let v ← alloc.vec.from_elem (core.clone.CloneArray L core.clone.CloneU64) a i
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize L (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U16.Insts.ZeroizeDefaultIsZeroes) held.digits
  let i1 := alloc.vec.Vec.len v1
  let i2 ← i1 * count
  let out ← trees.zeros i2
  let weighted ← trees.zeros count
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U16.Insts.ZeroizeDefaultIsZeroes) held.digits
  let i3 := alloc.vec.Vec.len v2
  trees.holder_sums_on_loop0 { start := 0#usize, «end» := i3 } names label
    depth held.digits held.paths count level four sums out weighted

/-- [glaze_lasting::trees::holder_sums]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.holder_sums
  (names : trees.Names) (label : lanes.Prefix) (depth : Std.Usize)
  (held : trees.Punctured) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  trees.holder_sums_on 4#usize names label depth held count

/-- [glaze_lasting::trees::WIPE]
    Source: 'glaze/lasting/src/trees.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.trees.WIPE : Result Std.Usize := 1#usize <<< 14#i32

/-- [glaze_lasting::trees::{glaze_lasting::trees::Names}::new]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Names.new
  (sid : Array Std.U8 64#usize) (grower : Std.Usize) (holder : Std.Usize)
  («using» : Std.U8) :
  Result trees.Names
  := do
  let s ← lift (Array.to_slice sid)
  let i ← lift (UScalar.cast .U8 grower)
  let i1 ← lift (UScalar.cast .U8 holder)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ i, i1, «using» ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let p ← lanes.Prefix.new (Rust.toStr "glaze-lasting/node") s2
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let p1 ← lanes.Prefix.new (Rust.toStr "glaze-lasting/mark") s3
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let p2 ← lanes.Prefix.new (Rust.toStr "glaze-lasting/level-pad") s4
  let s5 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let v ← lanes.prefix_bytes (Rust.toStr "glaze-lasting/tree-check") s5
  ok { node := p, mark := p1, pad := p2, check := v }

/-- [glaze_lasting::trees::message_bytes]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.message_bytes (depth : Std.Usize) : Result Std.Usize := do
  let i ← 64#usize * depth
  i + 128#usize

/-- [glaze_lasting::trees::reversed]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.reversed_loop.body
  (y : Std.Usize) (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← y >>> i
    let i2 ← lift (i1 &&& 1#usize)
    let i3 ← bits - 1#usize
    let i4 ← i3 - i
    let i5 ← i2 <<< i4
    let out1 ← lift (out ||| i5)
    ok (cont (iter1, out1))

/-- [glaze_lasting::trees::reversed]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.reversed_loop
  (iter : core.ops.range.Range Std.Usize) (y : Std.Usize) (bits : Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => trees.reversed_loop.body y bits iter1 out1)
    (iter, out)

/-- [glaze_lasting::trees::reversed]:
    Source: 'glaze/lasting/src/trees.rs' -/
@[reducible]
def _root_.glaze_lasting.trees.reversed (y : Std.Usize) (bits : Std.Usize) : Result Std.Usize := do
  trees.reversed_loop { start := 0#usize, «end» := bits } y bits 0#usize

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::get]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.get_loop.body
  (self : trees.Level) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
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
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        { start := i, «end» := i2 }
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) self.words
    let i3 ← w * self.size
    let i4 ← i3 + place
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i4
    let a ← lift (core.num.U64.to_le_bytes i5)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::get]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.get_loop
  (iter : core.ops.range.Range Std.Usize) (self : trees.Level)
  (place : Std.Usize) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => trees.Level.get_loop.body self place iter1 out1)
    (iter, out)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::get]:
    Source: 'glaze/lasting/src/trees.rs' -/
@[reducible]
def _root_.glaze_lasting.trees.Level.get
  (self : trees.Level) (place : Std.Usize) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  trees.Level.get_loop { start := 0#usize, «end» := 4#usize } self place out

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::sum]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.sum_loop0_loop0.body
  (self : trees.Level) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) (trees.Level
    × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some p =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) self.words
    let i ← w * self.size
    let i1 ← i + p
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let x1 ← lift (x ^^^ i2)
    ok (cont (iter1, x1))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::sum]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.sum_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : trees.Level) (w : Std.Usize)
  (x : Std.U64) :
  Result (trees.Level × Std.U64)
  := do
  loop
    (fun (iter1, x1) => trees.Level.sum_loop0_loop0.body self w iter1 x1)
    (iter, x)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::sum]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.sum_loop0.body
  (first : Std.Usize) («end» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : trees.Level)
  (out : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level ×
    (zeroize.Zeroizing (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array
    Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let (self1, x) ←
      trees.Level.sum_loop0_loop0 { start := first, «end» } self w 0#u64
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i, «end» := i2 }
    let a1 ← lift (core.num.U64.to_le_bytes x)
    let s1 ← lift (Array.to_slice a1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a2 := index_mut_back s2
    let out1 := deref_mut_back a2
    ok (cont (iter1, self1, out1))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::sum]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.sum_loop0
  (iter : core.ops.range.Range Std.Usize) (self : trees.Level)
  (first : Std.Usize) («end» : Std.Usize)
  (out : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, self1, out1) => trees.Level.sum_loop0.body first «end» iter1
      self1 out1)
    (iter, self, out)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::sum]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.sum
  (self : trees.Level) (first : Std.Usize) («end» : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  trees.Level.sum_loop0 { start := 0#usize, «end» := 4#usize } self first «end»
    out

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::bytes]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.bytes_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let i3 ← trees.reversed y i1
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) out
    let i4 ← 32#usize * y
    let i5 ← y + 1#usize
    let i6 ← 32#usize * i5
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := i4, «end» := i6 }
    let s2 ←
      trees.Level.get { tree := i, level := i1, size := i2, words := s } i3 s1
    let v1 := index_mut_back s2
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::bytes]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => trees.Level.bytes_loop.body i i1 i2 s iter1 out1)
    (iter, out)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::bytes]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.bytes
  (self : trees.Level) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i ← 32#usize <<< self.level
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← 1#usize <<< self.level
  trees.Level.bytes_loop { start := 0#usize, «end» := i1 } self.tree 
    self.level self.size self.words out

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::marks]: loop body 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.marks_loop0_loop0_loop0.body
  (four : lanes.Sponges 4#usize) (l : Std.Usize) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))) ((lanes.Sponges
    4#usize) × (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, out))
  | some w =>
    let a ← Array.index_usize four.state w
    let i ← Array.index_usize a l
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) out
    let i1 ← 8#usize * y
    let i2 ← i1 + w
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i2
    let v1 := index_mut_back i
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::marks]: loop 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.marks_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (four : lanes.Sponges 4#usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (l : Std.Usize)
  (y : Std.Usize) :
  Result ((lanes.Sponges 4#usize) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U64)))
  := do
  loop
    (fun (iter1, out1) => trees.Level.marks_loop0_loop0_loop0.body four l y
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::marks]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.marks_loop0_loop0.body
  (i : Std.Usize) (n : Std.Usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (four : lanes.Sponges 4#usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lanes.Sponges
    4#usize) × (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    ((lanes.Sponges 4#usize) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, out))
  | some l =>
    let i1 ← p + l
    if i1 < n
    then
      let i2 ← p + l
      let y ← trees.reversed i2 i
      let (four1, out1) ←
        trees.Level.marks_loop0_loop0_loop0
          { start := 0#usize, «end» := 8#usize } four out l y
      ok (cont (iter1, four1, out1))
    else ok (cont (iter1, four, out))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::marks]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.marks_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (four : lanes.Sponges 4#usize) (n : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (p : Std.Usize) :
  Result ((lanes.Sponges 4#usize) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U64)))
  := do
  loop
    (fun (iter1, four1, out1) => trees.Level.marks_loop0_loop0.body i n p iter1
      four1 out1)
    (iter, four, out)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::marks]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.Level.marks_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (names : trees.Names)
  (n : Std.Usize) (four : lanes.Sponges 4#usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (p : Std.Usize) :
  Result (ControlFlow ((lanes.Sponges 4#usize) × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U64)) × Std.Usize) ((moulin_core.secret.Secret
    (alloc.vec.Vec Std.U64)) × (lanes.Sponges 4#usize)))
  := do
  if p < n
  then
    let (_, four1) ←
      trees.Level.start { tree := i, level := i1, size := i2, words := s } four
        names.mark p
    let (four2, out1) ←
      trees.Level.marks_loop0_loop0 { start := 0#usize, «end» := lanes.LANES }
        i1 four1 n out p
    let p1 ← p + lanes.LANES
    ok (cont (four2, out1, p1))
  else ok (done (out, four))

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::marks]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.Level.marks_loop0
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (four : lanes.Sponges 4#usize) (names : trees.Names) (n : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (p : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) × (lanes.Sponges
    4#usize))
  := do
  loop
    (fun (four1, out1, p1) => trees.Level.marks_loop0.body i i1 i2 s names n
      four1 out1 p1)
    (four, out, p)

/-- [glaze_lasting::trees::{glaze_lasting::trees::Level}::marks]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.Level.marks
  (self : trees.Level) (four : lanes.Sponges 4#usize) (names : trees.Names) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) × (lanes.Sponges
    4#usize))
  := do
  let n ← 1#usize <<< self.level
  let i ← 8#usize <<< self.level
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  trees.Level.marks_loop0 self.tree self.level self.size self.words four names
    n out 0#usize

/-- [glaze_lasting::trees::folded]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.folded_loop.body
  (marks : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize marks i
    let i2 ← i % 8#usize
    let i3 ← Array.index_usize out i2
    let i4 ← lift (i3 ^^^ i1)
    let a ← Array.update out i2 i4
    ok (cont (iter1, a))

/-- [glaze_lasting::trees::folded]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.folded_loop
  (iter : core.ops.range.Range Std.Usize) (marks : Slice Std.U64)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => trees.folded_loop.body marks iter1 out1)
    (iter, out)

/-- [glaze_lasting::trees::folded]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.folded
  (marks : Slice Std.U64) (first : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  let i ← 8#usize * first
  let i1 := Slice.len marks
  trees.folded_loop { start := i, «end» := i1 } marks out

/-- [glaze_lasting::trees::check]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.check_loop0_loop0.body
  (marks : Slice Std.U64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (bytes : zeroize.Zeroizing (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 64#usize))) (zeroize.Zeroizing (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some w =>
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let i1 ← 8#usize * w
    let i2 ← 8#usize * w
    let i3 ← i2 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i1, «end» := i3 }
    let i4 ← 8#usize * i
    let i5 ← i4 + w
    let i6 ← Slice.index_usize marks i5
    let a1 ← lift (core.num.U64.to_le_bytes i6)
    let s1 ← lift (Array.to_slice a1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a2 := index_mut_back s2
    let bytes1 := deref_mut_back a2
    ok (cont (iter1, bytes1))

/-- [glaze_lasting::trees::check]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.check_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (marks : Slice Std.U64)
  (bytes : zeroize.Zeroizing (Array Std.U8 64#usize)) (i : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, bytes1) => trees.check_loop0_loop0.body marks i iter1 bytes1)
    (iter, bytes)

/-- [glaze_lasting::trees::check]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.check_loop0.body
  (marks : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) (bytes : zeroize.Zeroizing (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof ×
    (zeroize.Zeroizing (Array Std.U8 64#usize))) mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let bytes1 ←
      trees.check_loop0_loop0 { start := 0#usize, «end» := 8#usize } marks
        bytes i
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1, bytes1))

/-- [glaze_lasting::trees::check]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.check_loop0
  (iter : core.ops.range.Range Std.Usize) (marks : Slice Std.U64)
  (x : mldsa.keccak.Xof) (bytes : zeroize.Zeroizing (Array Std.U8 64#usize)) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1, bytes1) => trees.check_loop0.body marks iter1 x1 bytes1)
    (iter, x, bytes)

/-- [glaze_lasting::trees::check]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.check
  (names : trees.Names) (depth : Std.Usize) (tree : Std.Usize)
  (marks : Slice Std.U64) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← mldsa.keccak.Xof.turbo_shake256 lanes.DOMAIN
  let s := alloc.vec.Vec.deref names.check
  let x1 ← mldsa.keccak.Xof.with x s
  let i ← trees.head tree depth 0#u64
  let a ← lift (core.num.U64.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let a1 := Array.repeat 64#usize 0#u8
  let bytes ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let i1 := Slice.len marks
  let i2 ← i1 / 8#usize
  let x3 ← trees.check_loop0 { start := 0#usize, «end» := i2 } marks x2 bytes
  mldsa.keccak.Xof.digest64 x3

/-- [glaze_lasting::trees::pad]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.pad
  (names : trees.Names) (tree : Std.Usize) (level : Std.Usize) (side : Std.U64)
  (string : Array Std.U8 32#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← trees.head tree level side
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let s1 ← lanes.Prefix.squeeze names.pad i string s
  let a2 := index_mut_back s1
  ok (deref_mut_back a2)

/-- [glaze_lasting::trees::grow]: loop body 3:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.grow_loop0_loop0_loop0_loop0.body
  (sum : zeroize.Zeroizing (Array Std.U8 32#usize))
  (cover : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) sum
    let i1 ← Array.index_usize a i
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) cover
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (i1 ^^^ i2)
    let v1 ← alloc.vec.Vec.push v i3
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting::trees::grow]: loop 3:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.grow_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (sum : zeroize.Zeroizing (Array Std.U8 32#usize))
  (cover : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => trees.grow_loop0_loop0_loop0_loop0.body sum cover
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::trees::grow]: loop body 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.grow_loop0_loop0_loop0.body
  (names : trees.Names) (depth : Std.Usize)
  (strings1 : Slice (Array (Array Std.U8 32#usize) 2#usize))
  (level : trees.Level) (t : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some side =>
    let i ← side <<< l
    let i1 ← side + 1#usize
    let i2 ← i1 <<< l
    let sum ← trees.Level.sum level i i2
    let i3 ← l + 1#usize
    let i4 ← lift (UScalar.cast .U64 side)
    let i5 ← depth * t
    let i6 ← i5 + l
    let a ← Slice.index_usize strings1 i6
    let a1 ← Array.index_usize a side
    let cover ← trees.pad names t i3 i4 a1
    let out1 ←
      trees.grow_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := 32#usize } out sum cover
    ok (cont (iter1, out1))

/-- [glaze_lasting::trees::grow]: loop 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.grow_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (names : trees.Names)
  (depth : Std.Usize)
  (strings1 : Slice (Array (Array Std.U8 32#usize) 2#usize))
  (level : trees.Level) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (t : Std.Usize) (l : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => trees.grow_loop0_loop0_loop0.body names depth
      strings1 level t l iter1 out1)
    (iter, out)

/-- [glaze_lasting::trees::grow]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.grow_loop0_loop0.body
  (names : trees.Names) (depth : Std.Usize)
  (strings1 : Slice (Array (Array Std.U8 32#usize) 2#usize)) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (level : trees.Level)
  (four : lanes.Sponges 4#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level ×
    (lanes.Sponges 4#usize) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
    (trees.Level × (lanes.Sponges 4#usize) × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (level, four, out))
  | some l =>
    let (level1, four1) ← trees.Level.grow level four names 0#u64
    let out1 ←
      trees.grow_loop0_loop0_loop0 { start := 0#usize, «end» := 2#usize } names
        depth strings1 level1 out t l
    ok (cont (iter1, level1, four1, out1))

/-- [glaze_lasting::trees::grow]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.grow_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (names : trees.Names)
  (depth : Std.Usize)
  (strings1 : Slice (Array (Array Std.U8 32#usize) 2#usize))
  (level : trees.Level) (four : lanes.Sponges 4#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (t : Std.Usize) :
  Result (trees.Level × (lanes.Sponges 4#usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, level1, four1, out1) => trees.grow_loop0_loop0.body names
      depth strings1 t iter1 level1 four1 out1)
    (iter, level, four, out)

/-- [glaze_lasting::trees::grow]: loop body 4:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.grow_loop0_loop1.body
  (all : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let i ← Array.index_usize all w
    let a ← lift (core.num.U64.to_le_bytes i)
    let s ← lift (Array.to_slice a)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting::trees::grow]: loop 4:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.grow_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (all : Array Std.U64 8#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => trees.grow_loop0_loop1.body all iter1 out1)
    (iter, out)

/-- [glaze_lasting::trees::grow]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.grow_loop0.body
  (names : trees.Names) (depth : Std.Usize)
  (roots : Slice (Array Std.U8 32#usize))
  (strings1 : Slice (Array (Array Std.U8 32#usize) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (level : trees.Level)
  (four : lanes.Sponges 4#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level ×
    (lanes.Sponges 4#usize) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let a ← Slice.index_usize roots t
    let s ← lift (Array.to_slice a)
    let level1 ← trees.Level.restart level t s
    let (level2, four1, out1) ←
      trees.grow_loop0_loop0 { start := 0#usize, «end» := depth } names depth
        strings1 level1 four out t
    let (marks, four2) ← trees.Level.marks level2 four1 names
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) marks
    let s1 := alloc.vec.Vec.deref v
    let all ← trees.folded s1 0#usize
    let out2 ←
      trees.grow_loop0_loop1 { start := 0#usize, «end» := 8#usize } out1 all
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out2
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) marks
    let s2 := alloc.vec.Vec.deref v2
    let a1 ← trees.check names depth t s2
    let s3 ← lift (Array.to_slice a1)
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s3
    let out3 := deref_mut_back v3
    ok (cont (iter1, level2, four2, out3))

/-- [glaze_lasting::trees::grow]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.grow_loop0
  (iter : core.ops.range.Range Std.Usize) (names : trees.Names)
  (depth : Std.Usize) (roots : Slice (Array Std.U8 32#usize))
  (strings1 : Slice (Array (Array Std.U8 32#usize) 2#usize))
  (level : trees.Level) (four : lanes.Sponges 4#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, level1, four1, out1) => trees.grow_loop0.body names depth
      roots strings1 iter1 level1 four1 out1)
    (iter, level, four, out)

/-- [glaze_lasting::trees::grow]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.grow
  (names : trees.Names) (depth : Std.Usize)
  (roots : Slice (Array Std.U8 32#usize))
  (strings1 : Slice (Array (Array Std.U8 32#usize) 2#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let level ← trees.Level.new depth
  let four ← lanes.Sponges.empty 4#usize
  let i := Slice.len roots
  let i1 ← trees.message_bytes depth
  let i2 ← i * i1
  let v := alloc.vec.Vec.with_capacity Std.U8 i2
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 := Slice.len roots
  trees.grow_loop0 { start := 0#usize, «end» := i3 } names depth roots strings1
    level four out

/-- [glaze_lasting::trees::turn]: loop body 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.turn_loop0_loop0_loop0.body
  (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some k =>
    let i ← Slice.index_usize low k
    let i1 ← Slice.index_usize high k
    let i2 ← lift (i ^^^ i1)
    let swap ← lift (i2 &&& mask)
    let i3 ← Slice.index_usize low k
    let i4 ← lift (i3 ^^^ swap)
    let s ← Slice.update low k i4
    let i5 ← Slice.index_usize high k
    let i6 ← lift (i5 ^^^ swap)
    let s1 ← Slice.update high k i6
    ok (cont (iter1, s, s1))

/-- [glaze_lasting::trees::turn]: loop 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.turn_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (mask : Std.U64)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => trees.turn_loop0_loop0_loop0.body mask iter1
      low1 high1)
    (iter, low, high)

/-- [glaze_lasting::trees::turn]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.turn_loop0_loop0.body
  (mask : Std.U64) (apart : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (marks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done marks)
  | some block =>
    let i ← 2#usize * apart
    let i1 ← i * block
    let i2 ← 2#usize * apart
    let i3 ← block + 1#usize
    let i4 ← i2 * i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) marks
        { start := i1, «end» := i4 }
    let ((low, high), split_at_mut_back) ←
      core.slice.Slice.split_at_mut s apart
    let (low1, high1) ←
      trees.turn_loop0_loop0_loop0 { start := 0#usize, «end» := apart } mask
        low high
    let s1 := split_at_mut_back (low1, high1)
    let marks1 := index_mut_back s1
    ok (cont (iter1, marks1))

/-- [glaze_lasting::trees::turn]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.turn_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (marks : Slice Std.U64)
  (mask : Std.U64) (apart : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, marks1) => trees.turn_loop0_loop0.body mask apart iter1
      marks1)
    (iter, marks)

/-- [glaze_lasting::trees::turn]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.turn_loop0.body
  (digit : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (marks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done marks)
  | some i =>
    let i1 ← digit >>> i
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← core.num.U64.wrapping_neg i2
    let mask ← core.hint.black_box i3
    let apart ← 8#usize <<< i
    let i4 := Slice.len marks
    let i5 ← 2#usize * apart
    let i6 ← i4 / i5
    let marks1 ←
      trees.turn_loop0_loop0 { start := 0#usize, «end» := i6 } marks mask apart
    ok (cont (iter1, marks1))

/-- [glaze_lasting::trees::turn]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.turn_loop0
  (iter : core.ops.range.Range Std.Usize) (marks : Slice Std.U64)
  (digit : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, marks1) => trees.turn_loop0.body digit iter1 marks1)
    (iter, marks)

/-- [glaze_lasting::trees::turn]:
    Source: 'glaze/lasting/src/trees.rs' -/
@[reducible]
def _root_.glaze_lasting.trees.turn
  (marks : Slice Std.U64) (depth : Std.Usize) (digit : Std.U64) :
  Result (Slice Std.U64)
  := do
  trees.turn_loop0 { start := 0#usize, «end» := depth } marks digit

/-- [glaze_lasting::trees::puncture]: loop body 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.puncture_loop0_loop0_loop0.body
  (m : Slice Std.U8) (l : Std.Usize) (k : Std.Usize)
  (known : zeroize.Zeroizing (Array Std.U8 32#usize))
  (cover : zeroize.Zeroizing (Array Std.U8 32#usize)) (second : Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (paths : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done paths)
  | some i =>
    let i1 ← 64#usize * l
    let i2 ← i1 + i
    let i3 ← Slice.index_usize m i2
    let i4 ← 64#usize * l
    let i5 ← i4 + i
    let i6 ← Slice.index_usize m i5
    let i7 ← 64#usize * l
    let i8 ← i7 + 32#usize
    let i9 ← i8 + i
    let i10 ← Slice.index_usize m i9
    let i11 ← lift (i6 ^^^ i10)
    let i12 ← lift (second &&& i11)
    let sent ← lift (i3 ^^^ i12)
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) cover
    let i13 ← Array.index_usize a i
    let i14 ← lift (sent ^^^ i13)
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) known
    let i15 ← Array.index_usize a1 i
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) paths
    let i16 ← 32#usize * k
    let i17 ← i16 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        i17
    let i18 ← lift (i14 ^^^ i15)
    let v1 := index_mut_back i18
    let paths1 := deref_mut_back v1
    ok (cont (iter1, paths1))

/-- [glaze_lasting::trees::puncture]: loop 2:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.puncture_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (paths : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (m : Slice Std.U8)
  (l : Std.Usize) (k : Std.Usize)
  (known : zeroize.Zeroizing (Array Std.U8 32#usize))
  (cover : zeroize.Zeroizing (Array Std.U8 32#usize)) (second : Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, paths1) => trees.puncture_loop0_loop0_loop0.body m l k known
      cover second iter1 paths1)
    (iter, paths)

/-- [glaze_lasting::trees::puncture]: loop body 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.puncture_loop0_loop0.body
  (names : trees.Names) (depth : Std.Usize) (choices : Slice Std.U8)
  (strings1 : Slice (Array Std.U8 32#usize)) (t : Std.Usize) (m : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (level : trees.Level)
  (four : lanes.Sponges 4#usize)
  (paths : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (digit : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level ×
    (lanes.Sponges 4#usize) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U8)) × Std.U64) (trees.Level × (lanes.Sponges 4#usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (level, four, paths, digit))
  | some l =>
    let i ← depth * t
    let k ← i + l
    let i1 ← depth * t
    let i2 ← i1 + l
    let i3 ← Slice.index_usize choices i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let side ← lift (i4 &&& 1#u64)
    let i5 ← lift (side ^^^ 1#u64)
    let (level1, four1) ← trees.Level.grow level four names i5
    let i6 ← 1#usize <<< l
    let i7 ← i6 + 1#usize
    let i8 ← 2#usize <<< l
    let known ← trees.Level.sum level1 i7 i8
    let i9 ← l + 1#usize
    let a ← Slice.index_usize strings1 k
    let cover ← trees.pad names t i9 side a
    let i10 ← lift (UScalar.cast .U8 side)
    let i11 ← lift (core.num.U8.wrapping_sub 0#u8 i10)
    let second ← core.hint.black_box i11
    let s ←
      trees.puncture_loop0_loop0_loop0 { start := 0#usize, «end» := 32#usize }
        paths m l k known cover second
    let a1 := Array.repeat 32#usize 0#u8
    let s1 ← lift (Array.to_slice a1)
    let level2 ← trees.Level.put level1 0#usize s1
    let i12 ← 1#usize <<< l
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let i13 ← 32#usize * k
    let i14 ← k + 1#usize
    let i15 ← 32#usize * i14
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i13, «end» := i15 }
    let level3 ← trees.Level.put level2 i12 s2
    let i16 ← digit <<< 1#i32
    let i17 ← lift (side ^^^ 1#u64)
    let digit1 ← lift (i16 ||| i17)
    ok (cont (iter1, level3, four1, s, digit1))

/-- [glaze_lasting::trees::puncture]: loop 1:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.puncture_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (names : trees.Names)
  (depth : Std.Usize) (choices : Slice Std.U8)
  (strings1 : Slice (Array Std.U8 32#usize)) (level : trees.Level)
  (four : lanes.Sponges 4#usize)
  (paths : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (t : Std.Usize)
  (m : Slice Std.U8) (digit : Std.U64) :
  Result (trees.Level × (lanes.Sponges 4#usize) × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U8)) × Std.U64)
  := do
  loop
    (fun (iter1, level1, four1, paths1, digit1) =>
      trees.puncture_loop0_loop0.body names depth choices strings1 t m iter1
      level1 four1 paths1 digit1)
    (iter, level, four, paths, digit)

/-- [glaze_lasting::trees::puncture]: loop body 3:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.puncture_loop0_loop1.body
  (depth : Std.Usize) (m : Slice Std.U8) (others : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (marks : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done marks)
  | some w =>
    let i ← 64#usize * depth
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) m
        { start := i }
    let i1 ← lanes.word s w
    let i2 ← Array.index_usize others w
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) marks
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        w
    let i3 ← lift (i1 ^^^ i2)
    let v1 := index_mut_back i3
    let marks1 := deref_mut_back v1
    ok (cont (iter1, marks1))

/-- [glaze_lasting::trees::puncture]: loop 3:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.puncture_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (depth : Std.Usize)
  (m : Slice Std.U8)
  (marks : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (others : Array Std.U64 8#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, marks1) => trees.puncture_loop0_loop1.body depth m others
      iter1 marks1)
    (iter, marks)

/-- [glaze_lasting::trees::puncture]: loop body 4:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.puncture_loop0_loop2.body
  (depth : Std.Usize) (m : Slice Std.U8) (hash : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some i =>
    let i1 ← Array.index_usize hash i
    let i2 ← 64#usize * depth
    let i3 ← i2 + 64#usize
    let i4 ← i3 + i
    let i5 ← Slice.index_usize m i4
    let i6 ← lift (i1 ^^^ i5)
    let i7 ← lift (UScalar.cast .U64 i6)
    let off1 ← lift (off ||| i7)
    ok (cont (iter1, off1))

/-- [glaze_lasting::trees::puncture]: loop 4:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.puncture_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (depth : Std.Usize) (off : Std.U64)
  (m : Slice Std.U8) (hash : Array Std.U8 64#usize) :
  Result Std.U64
  := do
  loop
    (fun (iter1, off1) => trees.puncture_loop0_loop2.body depth m hash iter1
      off1)
    (iter, off)

/-- [glaze_lasting::trees::puncture]: loop body 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.trees.puncture_loop0.body
  (names : trees.Names) (depth : Std.Usize) (message : Slice Std.U8)
  (choices : Slice Std.U8) (strings1 : Slice (Array Std.U8 32#usize))
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (level : trees.Level) (four : lanes.Sponges 4#usize) (off : Std.U64)
  (digits : moulin_core.secret.Secret (alloc.vec.Vec Std.U16))
  (paths : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × trees.Level ×
    (lanes.Sponges 4#usize) × Std.U64 × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U16)) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U8))) (Std.U64 × (moulin_core.secret.Secret (alloc.vec.Vec Std.U16)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (off, digits, paths))
  | some t =>
    let i ← size * t
    let i1 ← t + 1#usize
    let i2 ← size * i1
    let m ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := i, «end» := i2 }
    let a := Array.repeat 32#usize 0#u8
    let s ← lift (Array.to_slice a)
    let level1 ← trees.Level.restart level t s
    let (level2, four1, s1, digit) ←
      trees.puncture_loop0_loop0 { start := 0#usize, «end» := depth } names
        depth choices strings1 level1 four paths t m 0#u64
    let (marks, four2) ← trees.Level.marks level2 four1 names
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) marks
    let s2 := alloc.vec.Vec.deref v
    let others ← trees.folded s2 1#usize
    let marks1 ←
      trees.puncture_loop0_loop1 { start := 0#usize, «end» := 8#usize } depth m
        marks others
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) marks1
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s4 ← trees.turn s3 depth digit
    let v2 := deref_mut_back1 s4
    let marks2 := deref_mut_back v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) marks2
    let s5 := alloc.vec.Vec.deref v3
    let hash ← trees.check names depth t s5
    let off1 ←
      trees.puncture_loop0_loop2 { start := 0#usize, «end» := 64#usize } depth
        off m hash
    let (v4, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) digits
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        v4 t
    let i3 ← lift (UScalar.cast .U16 digit)
    let v5 := index_mut_back i3
    let s6 := deref_mut_back2 v5
    ok (cont (iter1, level2, four2, off1, s6, s1))

/-- [glaze_lasting::trees::puncture]: loop 0:
    Source: 'glaze/lasting/src/trees.rs' -/
@[rust_loop]
def _root_.glaze_lasting.trees.puncture_loop0
  (iter : core.ops.range.Range Std.Usize) (names : trees.Names)
  (depth : Std.Usize) (message : Slice Std.U8) (choices : Slice Std.U8)
  (strings1 : Slice (Array Std.U8 32#usize)) (size : Std.Usize)
  (level : trees.Level) (four : lanes.Sponges 4#usize) (off : Std.U64)
  (digits : moulin_core.secret.Secret (alloc.vec.Vec Std.U16))
  (paths : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (Std.U64 × (moulin_core.secret.Secret (alloc.vec.Vec Std.U16)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, level1, four1, off1, digits1, paths1) =>
      trees.puncture_loop0.body names depth message choices strings1 size iter1
      level1 four1 off1 digits1 paths1)
    (iter, level, four, off, digits, paths)

/-- [glaze_lasting::trees::puncture]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.puncture
  (names : trees.Names) (depth : Std.Usize) (message : Slice Std.U8)
  (choices : Slice Std.U8) (strings1 : Slice (Array Std.U8 32#usize)) :
  Result (trees.Punctured × Std.U64)
  := do
  let i := Slice.len choices
  let count ← i / depth
  let size ← trees.message_bytes depth
  let level ← trees.Level.new depth
  let four ← lanes.Sponges.empty 4#usize
  let v ← alloc.vec.from_elem core.clone.CloneU16 0#u16 count
  let digits ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U16.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← 32#usize * depth
  let i2 ← i1 * count
  let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let paths ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let (off, s, s1) ←
    trees.puncture_loop0 { start := 0#usize, «end» := count } names depth
      message choices strings1 size level four 0#u64 digits paths
  ok ({ digits := s, paths := s1 }, off)

/-- [glaze_lasting::trees::leaves]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.leaves
  (names : trees.Names) (depth : Std.Usize) (tree : Std.Usize)
  (root : Array Std.U8 32#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let level ← trees.Level.new depth
  let s ← lanes.Sponges.empty 4#usize
  let s1 ← lift (Array.to_slice root)
  let (level1, _) ← trees.Level.of_root level s names depth tree s1
  trees.Level.bytes level1

/-- [glaze_lasting::trees::turned_leaves]:
    Source: 'glaze/lasting/src/trees.rs' -/
def _root_.glaze_lasting.trees.turned_leaves
  (names : trees.Names) (depth : Std.Usize) (tree : Std.Usize)
  (held : trees.Punctured) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let level ← trees.Level.new depth
  let s ← lanes.Sponges.empty 4#usize
  let (level1, _) ← trees.Level.of_path level s names depth tree held
  trees.Level.bytes level1

end glaze_lasting
