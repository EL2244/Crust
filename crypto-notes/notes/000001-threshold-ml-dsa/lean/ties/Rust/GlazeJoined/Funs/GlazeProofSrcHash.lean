-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_proof::hash::above]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.hash.above_loop.body
  (below : Slice (Array Std.U8 64#usize)) (h : glaze_proof.hash.Hasher)
  (iter : core.ops.range.Range Std.Usize)
  (up : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done up)
  | some i =>
    let i1 ← 2#usize * i
    let a ← Slice.index_usize below i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let a1 ← Slice.index_usize below i3
    let a2 ← glaze_proof.hash.Hasher.node h a a1
    let up1 ← alloc.vec.Vec.push up a2
    ok (cont (iter1, up1))

/-- [glaze_proof::hash::above]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.hash.above_loop
  (iter : core.ops.range.Range Std.Usize)
  (below : Slice (Array Std.U8 64#usize)) (h : glaze_proof.hash.Hasher)
  (up : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, up1) => glaze_proof.hash.above_loop.body below h iter1 up1)
    (iter, up)

/-- [glaze_proof::hash::above]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_joined.glaze_proof.hash.above
  (below : Slice (Array Std.U8 64#usize)) (h : glaze_proof.hash.Hasher) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i := Slice.len below
  let i1 ← i / 2#usize
  let up := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i1
  let i2 := Slice.len below
  let i3 ← i2 / 2#usize
  glaze_proof.hash.above_loop { start := 0#usize, «end» := i3 } below h up

/-- [glaze_proof::hash::{glaze_proof::hash::Tree}::build]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.hash.Tree.build_loop.body
  (h : glaze_proof.hash.Hasher)
  (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (level : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
    × (alloc.vec.Vec (Array Std.U8 64#usize))) ((alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U8 64#usize))) × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let i := alloc.vec.Vec.len level
  if i > 1#usize
  then
    let s := alloc.vec.Vec.deref level
    let up ← glaze_proof.hash.above s h
    let levels1 ← alloc.vec.Vec.push levels level
    ok (cont (levels1, up))
  else ok (done (levels, level))

/-- [glaze_proof::hash::{glaze_proof::hash::Tree}::build]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.hash.Tree.build_loop
  (h : glaze_proof.hash.Hasher)
  (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (level : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (levels1, level1) => glaze_proof.hash.Tree.build_loop.body h levels1
      level1)
    (levels, level)

/-- [glaze_proof::hash::{glaze_proof::hash::Tree}::build]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_joined.glaze_proof.hash.Tree.build
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize))
  (h : glaze_proof.hash.Hasher) :
  Result glaze_proof.hash.Tree
  := do
  let i := alloc.vec.Vec.len leaves
  let b ← core.num.Usize.is_power_of_two i
  massert b
  let (levels, level) ←
    glaze_proof.hash.Tree.build_loop h (alloc.vec.Vec.new (alloc.vec.Vec (Array
      Std.U8 64#usize))) leaves
  let levels1 ← alloc.vec.Vec.push levels level
  ok { levels := levels1 }

/-- [glaze_proof::hash::{glaze_proof::hash::Tree}::root]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_joined.glaze_proof.hash.Tree.root
  (self : glaze_proof.hash.Tree) : Result (Array Std.U8 64#usize) := do
  let i := alloc.vec.Vec.len self.levels
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.U8 64#usize))) self.levels i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
    64#usize)) v 0#usize

/-- [glaze_proof::hash::{glaze_proof::hash::Tree}::level]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_joined.glaze_proof.hash.Tree.level
  (self : glaze_proof.hash.Tree) (height : Std.Usize) :
  Result (Slice (Array Std.U8 64#usize))
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.U8 64#usize))) self.levels height
  ok (alloc.vec.Vec.deref v)

/-- [glaze_proof::hash::add_missing]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.hash.add_missing_loop.body
  (places : Slice Std.Usize) (height : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize)
    (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let i1 := Slice.len places
  if i < i1
  then
    let b ← glaze_proof.hash.siblings places i
    if b
    then let i2 ← i + 2#usize
         ok (cont (out, i2))
    else
      let i2 ← Slice.index_usize places i
      let i3 ← lift (i2 ^^^ 1#usize)
      let out1 ← alloc.vec.Vec.push out (height, i3)
      let i4 ← i + 1#usize
      ok (cont (out1, i4))
  else ok (done out)

/-- [glaze_proof::hash::add_missing]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.hash.add_missing_loop
  (places : Slice Std.Usize) (height : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (i : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (out1, i1) => glaze_proof.hash.add_missing_loop.body places height
      out1 i1)
    (out, i)

/-- [glaze_proof::hash::add_missing]:
    Source: 'glaze/proof/src/hash.rs' -/
@[reducible]
def _root_.glaze_joined.glaze_proof.hash.add_missing
  (places : Slice Std.Usize) (height : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  glaze_proof.hash.add_missing_loop places height out 0#usize

/-- [glaze_proof::hash::wanted]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.hash.wanted_loop.body
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (Std.Usize × Std.Usize))) (alloc.vec.Vec
    (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some height =>
    let s := alloc.vec.Vec.deref places
    let out1 ← glaze_proof.hash.add_missing s height out
    let s1 := alloc.vec.Vec.deref places
    let places1 ← glaze_proof.hash.parents s1
    ok (cont (iter1, places1, out1))

/-- [glaze_proof::hash::wanted]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.hash.wanted_loop
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, places1, out1) => glaze_proof.hash.wanted_loop.body iter1
      places1 out1)
    (iter, places, out)

/-- [glaze_proof::hash::wanted]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_joined.glaze_proof.hash.wanted
  (positions : Slice Std.Usize) (log_n : Std.U32) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let places ← alloc.slice.Slice.to_vec core.clone.CloneUsize positions
  let i ← lift (UScalar.cast .Usize log_n)
  glaze_proof.hash.wanted_loop { start := 0#usize, «end» := i } places
    (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [glaze_proof::hash::{glaze_proof::hash::Tree}::open]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.hash.Tree.open_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (wanted : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) wanted n
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 64#usize))) v i
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) wanted n
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v1 i1
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [glaze_proof::hash::{glaze_proof::hash::Tree}::open]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.hash.Tree.open_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (wanted : alloc.vec.Vec (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => glaze_proof.hash.Tree.open_loop.body v wanted iter1
      out1)
    (iter, out)

/-- [glaze_proof::hash::{glaze_proof::hash::Tree}::open]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_joined.glaze_proof.hash.Tree.open
  (self : glaze_proof.hash.Tree) (positions : Slice Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i := alloc.vec.Vec.len self.levels
  let i1 ← i - 1#usize
  let i2 ← lift (UScalar.cast .U32 i1)
  let wanted ← glaze_proof.hash.wanted positions i2
  let i3 := alloc.vec.Vec.len wanted
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i3
  let i4 := alloc.vec.Vec.len wanted
  glaze_proof.hash.Tree.open_loop { start := 0#usize, «end» := i4 } self.levels
    wanted out

end glaze_joined
