-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.AllocSrcVecMod
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Zeroizing
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::keygen::compare::{impl core::default::Default for serac::keygen::compare::Nodes}::default]:
    Source: 'serac/src/keygen/compare.rs' -/
def _root_.serac.keygen.compare.Nodes.Insts.CoreDefaultDefault.default
  : Result keygen.compare.Nodes := do
  let z ←
    zeroize.Zeroizing.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64)
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))
  let z1 ←
    zeroize.Zeroizing.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64)
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))
  ok { count := (core.default.DefaultUsize.default), below := z, equal := z1 }

/-- Trait implementation: [serac::keygen::compare::{impl core::default::Default for serac::keygen::compare::Nodes}]
    Source: 'serac/src/keygen/compare.rs' -/
@[reducible]
def _root_.serac.keygen.compare.Nodes.Insts.CoreDefaultDefault : core.default.Default
  keygen.compare.Nodes := {
  default := keygen.compare.Nodes.Insts.CoreDefaultDefault.default
}

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::leaves]: loop body 0:
    Source: 'serac/src/keygen/compare.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.compare.Nodes.leaves_loop.body
  (bits : Slice Std.U64) (bounds : Slice Std.U64) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (below : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (equal : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
    ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (below, equal))
  | some i =>
    let i1 ← i / width
    let i2 ← Slice.index_usize bounds i1
    let i3 ← i % width
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u64)
    if i5 = 1#u64
    then
      let i6 ← Slice.index_usize bits i
      let i7 ← seed_engine.prime.sub 1#u64 i6
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) below
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          v i
      let v1 := index_mut_back i7
      let below1 := deref_mut_back v1
      ok (cont (iter1, below1, equal))
    else
      let i6 ← Slice.index_usize bits i
      let i7 ← seed_engine.prime.sub 1#u64 i6
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) equal
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          v i
      let v1 := index_mut_back i7
      let equal1 := deref_mut_back v1
      ok (cont (iter1, below, equal1))

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::leaves]: loop 0:
    Source: 'serac/src/keygen/compare.rs' -/
@[rust_loop]
def _root_.serac.keygen.compare.Nodes.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U64)
  (bounds : Slice Std.U64) (width : Std.Usize)
  (below : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (equal : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, below1, equal1) => keygen.compare.Nodes.leaves_loop.body bits
      bounds width iter1 below1 equal1)
    (iter, below, equal)

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::leaves]:
    Source: 'serac/src/keygen/compare.rs' -/
def _root_.serac.keygen.compare.Nodes.leaves
  (bits : Slice Std.U64) (bounds : Slice Std.U64) :
  Result keygen.compare.Nodes
  := do
  let count := Slice.len bounds
  let i := Slice.len bits
  let i1 := Slice.len bounds
  let width ← i / i1
  let i2 := Slice.len bits
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let below ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 bits
  let equal ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let i3 := Slice.len bits
  let (below1, equal1) ←
    keygen.compare.Nodes.leaves_loop { start := 0#usize, «end» := i3 } bits
      bounds width below equal
  ok { count, below := below1, equal := equal1 }

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::pairs]: loop body 0:
    Source: 'serac/src/keygen/compare.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.compare.Nodes.pairs_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (width : Std.Usize)
  (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec Std.U64) (right : alloc.vec.Vec Std.U64)
  (rest : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
    ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right, rest))
  | some i =>
    let i1 ← width / 2#usize
    let i2 ← i / i1
    let i3 ← i2 * width
    let i4 ← width / 2#usize
    let i5 ← i % i4
    let i6 ← 2#usize * i5
    let low ← i3 + i6
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z1
    let i7 ← low + 1#usize
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i7
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1
        low
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i10 ← low + 1#usize
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2
        i10
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        left i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        right i
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        rest i
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z1
    let i12 ← low + 1#usize
    let i13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v3
        i12
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z1
    let i14 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v4
        low
    let left1 := index_mut_back i8
    let i15 ← lanes + i
    let (_, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        left1 i15
    let right1 := index_mut_back1 i9
    let i16 ← lanes + i
    let (_, index_mut_back4) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        right1 i16
    let right2 := index_mut_back4 i14
    let left2 := index_mut_back3 i13
    let rest1 := index_mut_back2 i11
    ok (cont (iter1, left2, right2, rest1))

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::pairs]: loop 0:
    Source: 'serac/src/keygen/compare.rs' -/
@[rust_loop]
def _root_.serac.keygen.compare.Nodes.pairs_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (width : Std.Usize)
  (lanes : Std.Usize) (left : alloc.vec.Vec Std.U64)
  (right : alloc.vec.Vec Std.U64) (rest : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    Std.U64))
  := do
  loop
    (fun (iter1, left1, right1, rest1) => keygen.compare.Nodes.pairs_loop.body
      z z1 width lanes iter1 left1 right1 rest1)
    (iter, left, right, rest)

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::pairs]:
    Source: 'serac/src/keygen/compare.rs' -/
def _root_.serac.keygen.compare.Nodes.pairs
  (self : keygen.compare.Nodes) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    Std.U64))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.below
  let i := alloc.vec.Vec.len v
  let width ← i / self.count
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.below
  let i1 := alloc.vec.Vec.len v1
  let i2 ← i1 / self.count
  let i3 ← i2 / 2#usize
  let lanes ← self.count * i3
  let i4 ← 2#usize * lanes
  let left ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i4
  let i5 ← 2#usize * lanes
  let right ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i5
  let i6 ← 2#usize * lanes
  let rest ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i6
  keygen.compare.Nodes.pairs_loop { start := 0#usize, «end» := lanes }
    self.below self.equal width lanes left right rest

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::join]: loop body 0:
    Source: 'serac/src/keygen/compare.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.compare.Nodes.join_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (kept : Slice Std.U64)
  (width : Std.Usize) (lanes : Std.Usize) (half : Std.Usize) (next : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (below : alloc.vec.Vec Std.U64)
  (equal : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (below, equal))
  | some c =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← c + 1#usize
    let i1 ← i * width
    let i2 ← i1 - 1#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i2
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z1
    let i4 ← c + 1#usize
    let i5 ← i4 * width
    let i6 ← i5 - 1#usize
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i6
    let i8 ← c + 1#usize
    let i9 ← i8 * next
    let i10 ← i9 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        below i10
    let i11 ← c + 1#usize
    let i12 ← i11 * next
    let i13 ← i12 - 1#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        equal i13
    let below1 := index_mut_back i3
    let i14 ← c * next
    let i15 ← c * next
    let i16 ← i15 + half
    let (s, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) below1 { start := i14, «end» := i16 }
    let i17 ← c * half
    let i18 ← c + 1#usize
    let i19 ← i18 * half
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) kept { start := i17, «end» := i19 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let equal1 := index_mut_back1 i7
    let i20 ← c * next
    let i21 ← c * next
    let i22 ← i21 + half
    let (s3, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) equal1 { start := i20, «end» := i22 }
    let i23 ← c * half
    let i24 ← lanes + i23
    let i25 ← c + 1#usize
    let i26 ← i25 * half
    let i27 ← lanes + i26
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) kept { start := i24, «end» := i27 }
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s3 s4
    let equal2 := index_mut_back3 s5
    let below2 := index_mut_back2 s2
    ok (cont (iter1, below2, equal2))

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::join]: loop 0:
    Source: 'serac/src/keygen/compare.rs' -/
@[rust_loop]
def _root_.serac.keygen.compare.Nodes.join_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (kept : Slice Std.U64)
  (width : Std.Usize) (lanes : Std.Usize) (half : Std.Usize) (next : Std.Usize)
  (below : alloc.vec.Vec Std.U64) (equal : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, below1, equal1) => keygen.compare.Nodes.join_loop.body z z1
      kept width lanes half next iter1 below1 equal1)
    (iter, below, equal)

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::join]:
    Source: 'serac/src/keygen/compare.rs' -/
def _root_.serac.keygen.compare.Nodes.join
  (self : keygen.compare.Nodes) (kept : Slice Std.U64) :
  Result keygen.compare.Nodes
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.below
  let i := alloc.vec.Vec.len v
  let width ← i / self.count
  let i1 := Slice.len kept
  let lanes ← i1 / 2#usize
  let half ← width / 2#usize
  let next ← core.num.Usize.div_ceil width 2#usize
  let i2 ← self.count * next
  let below ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 ← self.count * next
  let equal ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let (below1, equal1) ←
    keygen.compare.Nodes.join_loop { start := 0#usize, «end» := self.count }
      self.below self.equal kept width lanes half next below equal
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) below1
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) equal1
  ok { self with below := z, equal := z1 }

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::step]:
    Source: 'serac/src/keygen/compare.rs' -/
def _root_.serac.keygen.compare.Nodes.step
  (self : keygen.compare.Nodes) (tree : keygen.compare.Tree)
  (run : seed_engine.run.Run) :
  Result (Bool × keygen.compare.Nodes × seed_engine.run.Run)
  := do
  let done1 ← seed_engine.run.Run.impl.done run
  if done1 < tree.from
  then ok (false, self, run)
  else
    let i := alloc.vec.Vec.len tree.levels
    let i1 ← tree.from + i
    if done1 > i1
    then ok (false, self, run)
    else
      let level ← done1 - tree.from
      let self1 ←
        if level > 0#usize
        then
          do
          let i2 ← level - 1#usize
          let (_, w) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
              seed_engine.program.Wire 3#usize) × seed_engine.program.Wire))
              tree.levels i2
          let s ← seed_engine.run.Run.wide run w
          keygen.compare.Nodes.join self s
        else ok self
      let i2 := alloc.vec.Vec.len tree.levels
      if level = i2
      then ok (true, self1, run)
      else
        let (left, right, rest) ← keygen.compare.Nodes.pairs self1
        let (a, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            seed_engine.program.Wire 3#usize) × seed_engine.program.Wire))
            tree.levels level
        let w ← Array.index_usize a 0#usize
        let run1 ← seed_engine.run.Run.give_primes run w left
        let (a1, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            seed_engine.program.Wire 3#usize) × seed_engine.program.Wire))
            tree.levels level
        let w1 ← Array.index_usize a1 1#usize
        let run2 ← seed_engine.run.Run.give_primes run1 w1 right
        let (a2, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            seed_engine.program.Wire 3#usize) × seed_engine.program.Wire))
            tree.levels level
        let w2 ← Array.index_usize a2 2#usize
        let run3 ← seed_engine.run.Run.give_primes run2 w2 rest
        ok (false, self1, run3)

/-- [serac::keygen::compare::{serac::keygen::compare::Nodes}::roots]:
    Source: 'serac/src/keygen/compare.rs' -/
def _root_.serac.keygen.compare.Nodes.roots
  (self : keygen.compare.Nodes) : Result (Slice Std.U64) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.below
  ok (alloc.vec.Vec.deref v)

end serac
