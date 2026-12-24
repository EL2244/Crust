-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Draw
import Rust.Glaze.Funs.Fixed
import Rust.Glaze.Funs.Quick
import Rust.Std.Extra.Isqrt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::rotation::DIM]
    Source: 'glaze/core/src/rotation.rs' -/
@[global_simps, irreducible] def _root_.glaze.rotation.DIM : Std.Usize := 257#usize

/-- [glaze::rotation::{glaze::rotation::Rotation}::apply]: loop body 0:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.apply_loop0.body
  (self : rotation.Rotation) (y : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (rotation.Rotation × (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, z))
  | some i =>
    let i1 ← Slice.index_usize y i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I8)
        self.signs i
    let i3 ← lift (IScalar.cast .I128 i2)
    let i4 ← -. i3
    let i5 ← fixed.times i1 i4
    let z1 ← alloc.vec.Vec.push z i5
    ok (cont (iter1, z1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::apply]: loop 0:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.apply_loop0
  (iter : core.ops.range.Range Std.Usize) (self : rotation.Rotation)
  (y : Slice Std.I128) (z : alloc.vec.Vec Std.I128) :
  Result (rotation.Rotation × (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, z1) => rotation.Rotation.apply_loop0.body self y iter1 z1)
    (iter, z)

/-- [glaze::rotation::{glaze::rotation::Rotation}::apply]: loop body 2:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.apply_loop1_loop0.body
  (z : alloc.vec.Vec Std.I128) (t : Std.Usize) (v : alloc.vec.Vec Std.I64)
  (iter : core.ops.range.Range Std.Usize) (dot : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dot)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← t + i
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) z i3
    let i5 ← fixed.times i2 i4
    let dot1 ← dot + i5
    ok (cont (iter1, dot1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::apply]: loop 2:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.apply_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.I128)
  (t : Std.Usize) (v : alloc.vec.Vec Std.I64) (dot : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, dot1) => rotation.Rotation.apply_loop1_loop0.body z t v iter1
      dot1)
    (iter, dot)

/-- [glaze::rotation::{glaze::rotation::Rotation}::apply]: loop body 3:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.apply_loop1_loop1.body
  (t : Std.Usize) (v : alloc.vec.Vec Std.I64) (alpha : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← fixed.times alpha i2
    let i4 ← 1#i128 <<< 39#i32
    let i5 ← i3 + i4
    let i6 ← i5 >>> 40#i32
    let i7 ← t + i
    let (i8, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        z i7
    let i9 ← i8 - i6
    let z1 := index_mut_back i9
    ok (cont (iter1, z1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::apply]: loop 3:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.apply_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.I128)
  (t : Std.Usize) (v : alloc.vec.Vec Std.I64) (alpha : Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, z1) => rotation.Rotation.apply_loop1_loop1.body t v alpha
      iter1 z1)
    (iter, z)

/-- [glaze::rotation::{glaze::rotation::Rotation}::apply]: loop body 1:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.apply_loop1.body
  (self : rotation.Rotation)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (z : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done z)
  | some t =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I64)) self.vectors t
    let i := alloc.vec.Vec.len v
    let dot ←
      rotation.Rotation.apply_loop1_loop0 { start := 0#usize, «end» := i } z t
        v 0#i128
    let i1 ← 2#i128 * dot
    let i2 ← 1#i128 <<< 40#i32
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        self.squares t
    let alpha ← fixed.mul_div i1 i2 i3
    let i4 := alloc.vec.Vec.len v
    let z1 ←
      rotation.Rotation.apply_loop1_loop1 { start := 0#usize, «end» := i4 } z t
        v alpha
    ok (cont (iter1, z1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::apply]: loop 1:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.apply_loop1
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (self : rotation.Rotation) (z : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, z1) => rotation.Rotation.apply_loop1.body self iter1 z1)
    (iter, z)

/-- [glaze::rotation::{glaze::rotation::Rotation}::apply]:
    Source: 'glaze/core/src/rotation.rs' -/
def _root_.glaze.rotation.Rotation.apply
  (self : rotation.Rotation) (y : Slice Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  let z := alloc.vec.Vec.with_capacity Std.I128 rotation.DIM
  let (self1, z1) ←
    rotation.Rotation.apply_loop0 { start := 0#usize, «end» := rotation.DIM }
      self y z
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := rotation.DIM }
  rotation.Rotation.apply_loop1 iter self1 z1

/-- [glaze::rotation::ENTRY_BITS]
    Source: 'glaze/core/src/rotation.rs' -/
@[global_simps, irreducible] def _root_.glaze.rotation.ENTRY_BITS : Std.U32 := 28#u32

/-- [glaze::rotation::ROTATION_BITS]
    Source: 'glaze/core/src/rotation.rs' -/
@[global_simps, irreducible] def _root_.glaze.rotation.ROTATION_BITS : Std.U32 := 14#u32

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop body 0:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.expand_loop0.body
  (iter : core.array.iter.IntoIter (Slice Std.U8) 3#usize)
  («name» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.array.iter.IntoIter (Slice Std.U8) 3#usize) ×
    (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iter
  match o with
  | none => ok (done «name»)
  | some part =>
    let i := Slice.len part
    let i1 ← lift (UScalar.cast .U64 i)
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let name1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «name» s
    let name2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 name1 part
    ok (cont (iter1, name2))

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop 0:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.expand_loop0
  (iter : core.array.iter.IntoIter (Slice Std.U8) 3#usize)
  («name» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, name1) => rotation.Rotation.expand_loop0.body iter1 name1)
    (iter, «name»)

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop body 4:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.expand_loop1_loop0_loop0_loop0.body
  (m : Std.Usize) (iter : core.array.iter.IntoIter Std.I128 2#usize)
  (x : alloc.vec.Vec Std.I64) (norm2 : Std.I128) :
  Result (ControlFlow ((core.array.iter.IntoIter Std.I128 2#usize) ×
    (alloc.vec.Vec Std.I64) × Std.I128) ((alloc.vec.Vec Std.I64) × Std.I128))
  := do
  let (o, iter1) ←
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iter
  match o with
  | none => ok (done (x, norm2))
  | some g =>
    let i ← quick.BITS - rotation.ENTRY_BITS
    let i1 ← i - 1#u32
    let i2 ← 1#i128 <<< i1
    let i3 ← g + i2
    let i4 ← quick.BITS - rotation.ENTRY_BITS
    let v ← i3 >>> i4
    let i5 := alloc.vec.Vec.len x
    if i5 < m
    then
      let i6 ← v * v
      let norm21 ← norm2 + i6
      let i7 ← lift (IScalar.cast .I64 v)
      let x1 ← alloc.vec.Vec.push x i7
      ok (cont (iter1, x1, norm21))
    else ok (cont (iter1, x, norm2))

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop 4:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.expand_loop1_loop0_loop0_loop0
  (iter : core.array.iter.IntoIter Std.I128 2#usize) (m : Std.Usize)
  (x : alloc.vec.Vec Std.I64) (norm2 : Std.I128) :
  Result ((alloc.vec.Vec Std.I64) × Std.I128)
  := do
  loop
    (fun (iter1, x1, norm21) =>
      rotation.Rotation.expand_loop1_loop0_loop0_loop0.body m iter1 x1 norm21)
    (iter, x, norm2)

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop body 3:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.expand_loop1_loop0_loop0.body
  (m : Std.Usize) (d : draw.Draw) (x : alloc.vec.Vec Std.I64)
  (norm2 : Std.I128) :
  Result (ControlFlow (draw.Draw × (alloc.vec.Vec Std.I64) × Std.I128)
    (draw.Draw × (alloc.vec.Vec Std.I64) × Std.I128))
  := do
  let i := alloc.vec.Vec.len x
  if i < m
  then
    let ((a, b), d1) ← quick.pair d
    let iter ←
      Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (Array.make 2#usize [ a, b ])
    let (x1, norm21) ←
      rotation.Rotation.expand_loop1_loop0_loop0_loop0 iter m x norm2
    ok (cont (d1, x1, norm21))
  else ok (done (d, x, norm2))

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop 3:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.expand_loop1_loop0_loop0
  (d : draw.Draw) (m : Std.Usize) (x : alloc.vec.Vec Std.I64)
  (norm2 : Std.I128) :
  Result (draw.Draw × (alloc.vec.Vec Std.I64) × Std.I128)
  := do
  loop
    (fun (d1, x1, norm21) => rotation.Rotation.expand_loop1_loop0_loop0.body m
      d1 x1 norm21)
    (d, x, norm2)

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop body 2:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.expand_loop1_loop0.body
  (scale : Std.I128) (m : Std.Usize) (d : draw.Draw) :
  Result (ControlFlow draw.Draw (draw.Draw × (alloc.vec.Vec Std.I64)))
  := do
  let i ← m + 1#usize
  let x := alloc.vec.Vec.with_capacity Std.I64 i
  let (d1, x1, norm2) ← rotation.Rotation.expand_loop1_loop0_loop0 d m x 0#i128
  let i1 ← 4#i128 * norm2
  let i2 ← lift (UScalar.hcast .I128 m)
  let i3 ← i2 * scale
  let i4 ← i3 * scale
  if i1 >= i4
  then ok (done (d1, x1))
  else ok (cont d1)

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop 2:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.expand_loop1_loop0
  (d : draw.Draw) (scale : Std.I128) (m : Std.Usize) :
  Result (draw.Draw × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun d1 => rotation.Rotation.expand_loop1_loop0.body scale m d1)
    d

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop body 5:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.expand_loop1_loop1.body
  (x : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (n2 : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n2)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) x i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) x i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← i2 * i4
    let i6 ← lift (IScalar.hcast .U128 i5)
    let n21 ← n2 + i6
    ok (cont (iter1, n21))

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop 5:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.expand_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.I64)
  (n2 : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, n21) => rotation.Rotation.expand_loop1_loop1.body x iter1 n21)
    (iter, n2)

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop body 6:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.expand_loop1_loop2.body
  (v : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (sq : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sq)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← i2 * i4
    let sq1 ← sq + i5
    ok (cont (iter1, sq1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop 6:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.expand_loop1_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I64)
  (sq : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sq1) => rotation.Rotation.expand_loop1_loop2.body v iter1 sq1)
    (iter, sq)

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop body 1:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.expand_loop1.body
  (scale : Std.I128) (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (vectors : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (squares : alloc.vec.Vec Std.I128) (signs : alloc.vec.Vec Std.I8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec Std.I128) ×
    (alloc.vec.Vec Std.I8)) ((alloc.vec.Vec (alloc.vec.Vec Std.I64)) ×
    (alloc.vec.Vec Std.I128) × (alloc.vec.Vec Std.I8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (vectors, squares, signs))
  | some t =>
    let m ← rotation.DIM - t
    let (d1, x) ← rotation.Rotation.expand_loop1_loop0 d scale m
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) x
        0#usize
    let s ← if i >= 0#i64
            then ok 1#i8
            else ok (-1)#i8
    let n2 ←
      rotation.Rotation.expand_loop1_loop1 { start := 0#usize, «end» := m } x
        0#u128
    let i1 ← 4#u128 * n2
    let i2 ← core.num.U128.isqrt i1
    let r ← core.num.U128.div_ceil i2 2#u128
    let i3 ← lift (IScalar.cast .I64 s)
    let i4 ← lift (UScalar.hcast .I64 r)
    let i5 ← i3 * i4
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) x
        0#usize
    let i7 ← i6 + i5
    let v := index_mut_back i7
    let sq ←
      rotation.Rotation.expand_loop1_loop2 { start := 0#usize, «end» := m } v
        0#i128
    let vectors1 ← alloc.vec.Vec.push vectors v
    let squares1 ← alloc.vec.Vec.push squares sq
    let signs1 ← alloc.vec.Vec.push signs s
    ok (cont (iter1, d1, vectors1, squares1, signs1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]: loop 1:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.expand_loop1
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (vectors : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (squares : alloc.vec.Vec Std.I128) (signs : alloc.vec.Vec Std.I8)
  (scale : Std.I128) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec Std.I128) ×
    (alloc.vec.Vec Std.I8))
  := do
  loop
    (fun (iter1, d1, vectors1, squares1, signs1) =>
      rotation.Rotation.expand_loop1.body scale iter1 d1 vectors1 squares1
      signs1)
    (iter, d, vectors, squares, signs)

/-- [glaze::rotation::{glaze::rotation::Rotation}::expand]:
    Source: 'glaze/core/src/rotation.rs' -/
def _root_.glaze.rotation.Rotation.expand
  (seed : Slice Std.U8) (party : Std.Usize) (attempt : Std.Usize) :
  Result rotation.Rotation
  := do
  let i := Slice.len seed
  let i1 ← i + 24#usize
  let «name» := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← lift (UScalar.cast .U64 party)
  let a ← lift (core.num.U64.to_le_bytes i2)
  let s ← lift (Array.to_slice a)
  let i3 ← lift (UScalar.cast .U64 attempt)
  let a1 ← lift (core.num.U64.to_le_bytes i3)
  let s1 ← lift (Array.to_slice a1)
  let iter ←
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 3#usize [ seed, s, s1 ])
  let name1 ← rotation.Rotation.expand_loop0 iter «name»
  let i4 ← lift (UScalar.cast .U64 party)
  let a2 ← lift (core.num.U64.to_le_bytes i4)
  let s2 ← lift (Array.to_slice a2)
  let i5 ← lift (UScalar.cast .U64 attempt)
  let a3 ← lift (core.num.U64.to_le_bytes i5)
  let s3 ← lift (Array.to_slice a3)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ seed, s2, s3 ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/rotation") s4
  let vectors :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.I64) rotation.DIM
  let squares := alloc.vec.Vec.with_capacity Std.I128 rotation.DIM
  let signs := alloc.vec.Vec.with_capacity Std.I8 rotation.DIM
  let scale ← 1#i128 <<< rotation.ENTRY_BITS
  let (vectors1, squares1, signs1) ←
    rotation.Rotation.expand_loop1 { start := 0#usize, «end» := rotation.DIM }
      d vectors squares signs scale
  ok
    {
      vectors := vectors1,
      squares := squares1,
      signs := signs1,
      «name» := name1
    }

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded::DOWN]
    Source: 'glaze/core/src/rotation.rs' -/
@[global_simps, irreducible]
def _root_.glaze.rotation.Rotation.rounded.DOWN : Std.U32 := 3#u32

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded::B]
    Source: 'glaze/core/src/rotation.rs' -/
@[global_simps, irreducible]
def _root_.glaze.rotation.Rotation.rounded.B : Std.U32 := 40#u32

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop body 0:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.rounded_loop0.body
  (self : rotation.Rotation) (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 257#usize))) (rotation.Rotation × (alloc.vec.Vec (Array Std.I64
    257#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, cols))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I8)
        self.signs j
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← -. i1
    let i3 ← i2 <<< rotation.Rotation.rounded.B
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 257#usize)) cols j
    let a1 ← Array.update a j i3
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop 0:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.rounded_loop0
  (iter : core.ops.range.Range Std.Usize) (self : rotation.Rotation)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) :
  Result (rotation.Rotation × (alloc.vec.Vec (Array Std.I64 257#usize)))
  := do
  loop
    (fun (iter1, cols1) => rotation.Rotation.rounded_loop0.body self iter1
      cols1)
    (iter, cols)

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop body 2:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.rounded_loop1_loop0.body
  (self : rotation.Rotation) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I64 257#usize)
  (sq : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    257#usize) × Std.I128) (rotation.Rotation × (Array Std.I64 257#usize) ×
    Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, v, sq))
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I64)) self.vectors t
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 i
    let i2 ← rotation.Rotation.rounded.DOWN - 1#u32
    let i3 ← 1#i64 <<< i2
    let i4 ← i1 + i3
    let i5 ← i4 >>> rotation.Rotation.rounded.DOWN
    let v2 ← Array.update v i i5
    let i6 ← Array.index_usize v2 i
    let i7 ← lift (IScalar.cast .I128 i6)
    let i8 ← Array.index_usize v2 i
    let i9 ← lift (IScalar.cast .I128 i8)
    let i10 ← i7 * i9
    let sq1 ← sq + i10
    ok (cont (iter1, v2, sq1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop 2:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.rounded_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : rotation.Rotation)
  (t : Std.Usize) (v : Array Std.I64 257#usize) (sq : Std.I128) :
  Result (rotation.Rotation × (Array Std.I64 257#usize) × Std.I128)
  := do
  loop
    (fun (iter1, v1, sq1) => rotation.Rotation.rounded_loop1_loop0.body self t
      iter1 v1 sq1)
    (iter, v, sq)

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop body 4:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.rounded_loop1_loop1_loop0.body
  (v : Array Std.I64 257#usize) (col : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (dot : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dot)
  | some i =>
    let i1 ← Array.index_usize v i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← Slice.index_usize col i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← i2 * i4
    let dot1 ← dot + i5
    ok (cont (iter1, dot1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop 4:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.rounded_loop1_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I64 257#usize)
  (col : Slice Std.I64) (dot : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, dot1) => rotation.Rotation.rounded_loop1_loop1_loop0.body v
      col iter1 dot1)
    (iter, dot)

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop body 5:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.rounded_loop1_loop1_loop1.body
  (v : Array Std.I64 257#usize) (alpha : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (col : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done col)
  | some i =>
    let i1 ← Array.index_usize v i
    let i2 ← alpha * i1
    let i3 ← 1#i64 <<< 19#i32
    let i4 ← i2 + i3
    let i5 ← i4 >>> 20#i32
    let i6 ← Slice.index_usize col i
    let i7 ← i6 - i5
    let s ← Slice.update col i i7
    ok (cont (iter1, s))

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop 5:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.rounded_loop1_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I64 257#usize)
  (col : Slice Std.I64) (alpha : Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, col1) => rotation.Rotation.rounded_loop1_loop1_loop1.body v
      alpha iter1 col1)
    (iter, col)

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop body 3:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.rounded_loop1_loop1.body
  (t : Std.Usize) (len : Std.Usize) (v : Array Std.I64 257#usize)
  (sq : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 257#usize))) (alloc.vec.Vec (Array Std.I64 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cols)
  | some j =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 257#usize)) cols j
    let (col, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.I64)) a
        { start := t }
    let dot ←
      rotation.Rotation.rounded_loop1_loop1_loop0
        { start := 0#usize, «end» := len } v col 0#i128
    let i ← 2#i128 * dot
    let i1 ← i <<< 20#i32
    let alpha ← i1 / sq
    let alpha1 ← lift (IScalar.cast .I64 alpha)
    let col1 ←
      rotation.Rotation.rounded_loop1_loop1_loop1
        { start := 0#usize, «end» := len } v col alpha1
    let a1 := index_mut_back1 col1
    let cols1 := index_mut_back a1
    ok (cont (iter1, cols1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop 3:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.rounded_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) (t : Std.Usize)
  (len : Std.Usize) (v : Array Std.I64 257#usize) (sq : Std.I128) :
  Result (alloc.vec.Vec (Array Std.I64 257#usize))
  := do
  loop
    (fun (iter1, cols1) => rotation.Rotation.rounded_loop1_loop1.body t len v
      sq iter1 cols1)
    (iter, cols)

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop body 1:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.rounded_loop1.body
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (self : rotation.Rotation) (cols : alloc.vec.Vec (Array Std.I64 257#usize)) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × rotation.Rotation × (alloc.vec.Vec (Array Std.I64
    257#usize))) (rotation.Rotation × (alloc.vec.Vec (Array Std.I64
    257#usize))))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (self, cols))
  | some t =>
    let len ← rotation.DIM - t
    let v := Array.repeat 257#usize 0#i64
    let (self1, v1, sq) ←
      rotation.Rotation.rounded_loop1_loop0 { start := 0#usize, «end» := len }
        self t v 0#i128
    if sq = 0#i128
    then ok (cont (iter1, self1, cols))
    else
      let cols1 ←
        rotation.Rotation.rounded_loop1_loop1
          { start := t, «end» := rotation.DIM } cols t len v1 sq
      ok (cont (iter1, self1, cols1))

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop 1:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.rounded_loop1
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (self : rotation.Rotation) (cols : alloc.vec.Vec (Array Std.I64 257#usize)) :
  Result (rotation.Rotation × (alloc.vec.Vec (Array Std.I64 257#usize)))
  := do
  loop
    (fun (iter1, self1, cols1) => rotation.Rotation.rounded_loop1.body iter1
      self1 cols1)
    (iter, self, cols)

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop body 7:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.rounded_loop2_loop0.body
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec Std.I16) (b4 : Array Std.U8 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec Std.I16) × (Array Std.U8 4#usize)) (draw.Draw ×
    (alloc.vec.Vec Std.I16) × (Array Std.U8 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out, b4))
  | some j =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b4)
    let (d1, s1) ← draw.Draw.fill d s
    let b41 := to_slice_mut_back s1
    let i1 ← lift (core.num.U32.from_le_bytes b41)
    let i2 ← rotation.Rotation.rounded.B - rotation.ROTATION_BITS
    let i3 ← 1#u32 <<< i2
    let i4 ← i3 - 1#u32
    let i5 ← lift (i1 &&& i4)
    let u ← lift (UScalar.hcast .I64 i5)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        257#usize)) cols j
    let i6 ← Array.index_usize a i
    let i7 ← i6 + u
    let i8 ← rotation.Rotation.rounded.B - rotation.ROTATION_BITS
    let i9 ← i7 >>> i8
    let i10 ← i * rotation.DIM
    let i11 ← i10 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I16)
        out i11
    let i12 ← lift (IScalar.cast .I16 i9)
    let out1 := index_mut_back i12
    ok (cont (iter1, d1, out1, b41))

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop 7:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.rounded_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) (d : draw.Draw)
  (out : alloc.vec.Vec Std.I16) (b4 : Array Std.U8 4#usize) (i : Std.Usize) :
  Result (draw.Draw × (alloc.vec.Vec Std.I16) × (Array Std.U8 4#usize))
  := do
  loop
    (fun (iter1, d1, out1, b41) => rotation.Rotation.rounded_loop2_loop0.body
      cols i iter1 d1 out1 b41)
    (iter, d, out, b4)

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop body 6:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze.rotation.Rotation.rounded_loop2.body
  (cols : alloc.vec.Vec (Array Std.I64 257#usize))
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec Std.I16) (b4 : Array Std.U8 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec Std.I16) × (Array Std.U8 4#usize)) (alloc.vec.Vec Std.I16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (d1, out1, b41) ←
      rotation.Rotation.rounded_loop2_loop0
        { start := 0#usize, «end» := rotation.DIM } cols d out b4 i
    ok (cont (iter1, d1, out1, b41))

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]: loop 6:
    Source: 'glaze/core/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze.rotation.Rotation.rounded_loop2
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) (d : draw.Draw)
  (out : alloc.vec.Vec Std.I16) (b4 : Array Std.U8 4#usize) :
  Result (alloc.vec.Vec Std.I16)
  := do
  loop
    (fun (iter1, d1, out1, b41) => rotation.Rotation.rounded_loop2.body cols
      iter1 d1 out1 b41)
    (iter, d, out, b4)

/-- [glaze::rotation::{glaze::rotation::Rotation}::rounded]:
    Source: 'glaze/core/src/rotation.rs' -/
def _root_.glaze.rotation.Rotation.rounded
  (self : rotation.Rotation) : Result (alloc.vec.Vec Std.I16) := do
  let a := Array.repeat 257#usize 0#i64
  let cols ←
    alloc.vec.from_elem (core.clone.CloneArray 257#usize core.clone.CloneI64) a
      rotation.DIM
  let (self1, cols1) ←
    rotation.Rotation.rounded_loop0 { start := 0#usize, «end» := rotation.DIM }
      self cols
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := rotation.DIM }
  let (self2, cols2) ← rotation.Rotation.rounded_loop1 iter self1 cols1
  let s := alloc.vec.Vec.deref self2.name
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/rotation-round") s1
  let i ← rotation.DIM * rotation.DIM
  let out ← alloc.vec.from_elem core.clone.CloneI16 0#i16 i
  let b4 := Array.repeat 4#usize 0#u8
  rotation.Rotation.rounded_loop2 { start := 0#usize, «end» := rotation.DIM }
    cols2 d out b4

end glaze
