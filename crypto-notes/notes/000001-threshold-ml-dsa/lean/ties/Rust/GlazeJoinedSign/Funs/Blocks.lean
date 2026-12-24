-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedSign.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::blocks::fixed]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.fixed
  (context : Slice Std.U8) (seed : Array Std.U8 32#usize) (k : Std.Usize) :
  Result glaze.latent.Fixed
  := do
  let s ← lift (Array.to_slice seed)
  let i ← lift (UScalar.cast .U64 k)
  let a ← lift (core.num.U64.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ context, s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/fix") s2
  let (f, _) ← glaze.latent.fix d
  ok f

/-- [glaze_joined::blocks::pre]: loop body 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.blocks.pre_loop.body
  (f : glaze.latent.Fixed) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.I32 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    257#usize)) (glaze.latent.Fixed × (Array Std.I32 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, a))
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) f.a t
    let i1 ← lift (IScalar.cast .I32 i)
    let a1 ← Array.update a t i1
    ok (cont (iter1, a1))

/-- [glaze_joined::blocks::pre]: loop 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop]
def _root_.glaze_joined.blocks.pre_loop
  (iter : core.ops.range.Range Std.Usize) (f : glaze.latent.Fixed)
  (a : Array Std.I32 257#usize) :
  Result (glaze.latent.Fixed × (Array Std.I32 257#usize))
  := do
  loop
    (fun (iter1, a1) => blocks.pre_loop.body f iter1 a1)
    (iter, a)

/-- [glaze_joined::blocks::pre]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.pre
  (f : glaze.latent.Fixed) (e : Slice glaze_proof.field.Fp)
  (mu : Slice (Array glaze_proof.field.Fp 4#usize)) (k : Std.Usize) :
  Result relation.Pre
  := do
  let a := Array.repeat 257#usize 0#i32
  let (f1, a1) ← blocks.pre_loop { start := 0#usize, «end» := 257#usize } f a
  let g ← k / 4#usize
  let i ← 4#usize * g
  let f2 ← Slice.index_usize e i
  let i1 ← 4#usize * g
  let i2 ← i1 + 1#usize
  let f3 ← Slice.index_usize e i2
  let i3 ← 4#usize * g
  let i4 ← i3 + 2#usize
  let f4 ← Slice.index_usize e i4
  let i5 ← 4#usize * g
  let i6 ← i5 + 3#usize
  let f5 ← Slice.index_usize e i6
  let i7 ← lift (UScalar.cast .U8 f1.j)
  let i8 ← lift (UScalar.cast .U8 f1.j2)
  let a2 ← Slice.index_usize mu g
  ok
    {
      a := a1,
      j := (Array.make 2#usize [ i7, i8 ]),
      e := (Array.make 4#usize [ f2, f3, f4, f5 ]),
      mu := a2
    }

/-- [glaze_joined::blocks::wipe]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.wipe (pre : relation.Pre) : Result relation.Pre := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) pre.a
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) pre.j
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) pre.e
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) pre.mu
  ok { a, j := a1, e := a2, mu := a3 }

/-- [glaze_joined::blocks::pair]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.pair
  (label : Slice Std.U8) (size : Std.Usize) (context : Slice Std.U8)
  (left : Array Std.U8 64#usize) (right : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let out := Array.repeat 64#usize 0#u8
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) left
      { «end» := size }
  let x2 ← mldsa.keccak.Xof.absorb x1 s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) right
      { «end» := size }
  let x3 ← mldsa.keccak.Xof.absorb x2 s1
  let s2 ← mldsa.keccak.Xof.finish x3
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := size }
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  ok (index_mut_back s4)

/-- [glaze_joined::blocks::parent]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.parent
  (size : Std.Usize) (context : Slice Std.U8) (left : Array Std.U8 64#usize)
  (right : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8, 45#u8,
        116#u8, 114#u8, 101#u8, 101#u8
        ]))
  blocks.pair s size context left right

/-- [glaze_joined::blocks::shorts]: loop body 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.blocks.shorts_loop.body
  (size : Std.Usize) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := size }
    let i1 ← i * size
    let i2 ← i + 1#usize
    let i3 ← i2 * size
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := index_mut_back1 s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [glaze_joined::blocks::shorts]: loop 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop]
def _root_.glaze_joined.blocks.shorts_loop
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => blocks.shorts_loop.body size b iter1 out1)
    (iter, out)

/-- [glaze_joined::blocks::shorts]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.shorts
  (size : Std.Usize) (b : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len b
  let i1 ← i / size
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      i1
  let i2 := alloc.vec.Vec.len out
  blocks.shorts_loop { start := 0#usize, «end» := i2 } size b out

/-- [glaze_joined::blocks::packed]: loop body 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.blocks.packed_loop.body
  (size : Std.Usize) (digests : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize digests i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := size }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_joined::blocks::packed]: loop 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop]
def _root_.glaze_joined.blocks.packed_loop
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (digests : Slice (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => blocks.packed_loop.body size digests iter1 out1)
    (iter, out)

/-- [glaze_joined::blocks::packed]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.packed
  (size : Std.Usize) (digests : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len digests
  let i1 ← size * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len digests
  blocks.packed_loop { start := 0#usize, «end» := i2 } size digests out

/-- [glaze_joined::blocks::depth]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.depth (n : Std.Usize) : Result Std.Usize := do
  glaze.tree.depth n

/-- [glaze_joined::blocks::root_and_path]: loop body 1:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.blocks.root_and_path_loop0_loop0.body
  (size : Std.Usize) (context : Slice Std.U8)
  (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some j =>
    let i ← 2#usize * j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) level i
    let i1 ← 2#usize * j
    let i2 ← i1 + 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) level i2
    let a2 ← blocks.parent size context a a1
    let next1 ← alloc.vec.Vec.push next a2
    ok (cont (iter1, next1))

/-- [glaze_joined::blocks::root_and_path]: loop 1:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop]
def _root_.glaze_joined.blocks.root_and_path_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (context : Slice Std.U8) (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (next : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, next1) => blocks.root_and_path_loop0_loop0.body size context
      level iter1 next1)
    (iter, next)

/-- [glaze_joined::blocks::root_and_path]: loop body 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.blocks.root_and_path_loop0.body
  (size : Std.Usize) (context : Slice Std.U8)
  (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (path : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    (Array Std.U8 64#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.U8
    64#usize)) × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let i := alloc.vec.Vec.len level
  if i > 1#usize
  then
    let i1 ← lift («at» ^^^ 1#usize)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) level i1
    let path1 ← alloc.vec.Vec.push path a
    let i2 := alloc.vec.Vec.len level
    let i3 ← i2 / 2#usize
    let next := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i3
    let i4 := alloc.vec.Vec.len level
    let i5 ← i4 / 2#usize
    let next1 ←
      blocks.root_and_path_loop0_loop0 { start := 0#usize, «end» := i5 } size
        context level next
    let at1 ← «at» / 2#usize
    ok (cont (next1, path1, at1))
  else ok (done (level, path))

/-- [glaze_joined::blocks::root_and_path]: loop 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop]
def _root_.glaze_joined.blocks.root_and_path_loop0
  (size : Std.Usize) (context : Slice Std.U8)
  (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (path : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec (Array
    Std.U8 64#usize)))
  := do
  loop
    (fun (level1, path1, at1) => blocks.root_and_path_loop0.body size context
      level1 path1 at1)
    (level, path, «at»)

/-- [glaze_joined::blocks::root_and_path]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.root_and_path
  (size : Std.Usize) (context : Slice Std.U8)
  (leaves : Slice (Array Std.U8 64#usize)) (i : Std.Usize) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let level ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
      core.clone.CloneU8) leaves
  let i1 := Slice.len leaves
  let i2 ← blocks.depth i1
  let i3 ← 1#usize <<< i2
  let a := Array.repeat 64#usize 0#u8
  let level1 ←
    alloc.vec.Vec.resize (core.clone.CloneArray 64#usize core.clone.CloneU8)
      level i3 a
  let (level2, path) ←
    blocks.root_and_path_loop0 size context level1 (alloc.vec.Vec.new (Array
      Std.U8 64#usize)) i
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) level2 0#usize
  ok (a1, path)

/-- [glaze_joined::blocks::climb]: loop body 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.blocks.climb_loop.body
  (size : Std.Usize) (context : Slice Std.U8)
  (path : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U8 64#usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × Std.Usize) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some j =>
    let i ← «at» % 2#usize
    let h1 ←
      if i = 0#usize
      then do
           let a ← Slice.index_usize path j
           blocks.parent size context h a
      else do
           let a ← Slice.index_usize path j
           blocks.parent size context a h
    let at1 ← «at» / 2#usize
    ok (cont (iter1, h1, at1))

/-- [glaze_joined::blocks::climb]: loop 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop]
def _root_.glaze_joined.blocks.climb_loop
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (context : Slice Std.U8) (path : Slice (Array Std.U8 64#usize))
  (h : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, h1, at1) => blocks.climb_loop.body size context path iter1 h1
      at1)
    (iter, h, «at»)

/-- [glaze_joined::blocks::climb]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.climb
  (size : Std.Usize) (context : Slice Std.U8) (leaf : Array Std.U8 64#usize)
  (i : Std.Usize) (path : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let i1 := Slice.len path
  blocks.climb_loop { start := 0#usize, «end» := i1 } size context path leaf i

/-- [glaze_joined::blocks::node]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.node
  (size : Std.Usize) (context : Slice Std.U8) (block : Array Std.U8 64#usize)
  (root : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8
        ]))
  blocks.pair s size context block root

/-- [glaze_joined::blocks::verified]: loop body 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.blocks.verified_loop.body
  (place1 : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some step =>
    let i ← place1 + size
    let i1 ← i - step
    let i2 ← i1 % size
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [glaze_joined::blocks::verified]: loop 0:
    Source: 'glaze/joined/src/blocks.rs' -/
@[rust_loop]
def _root_.glaze_joined.blocks.verified_loop
  (iter : core.ops.range.Range Std.Usize) (place1 : Std.Usize)
  (size : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => blocks.verified_loop.body place1 size iter1 out1)
    (iter, out)

/-- [glaze_joined::blocks::verified]:
    Source: 'glaze/joined/src/blocks.rs' -/
def _root_.glaze_joined.blocks.verified
  (place1 : Std.Usize) (size : Std.Usize) (t : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← t - 1#usize
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  blocks.verified_loop { start := 1#usize, «end» := t } place1 size out

end glaze_joined
