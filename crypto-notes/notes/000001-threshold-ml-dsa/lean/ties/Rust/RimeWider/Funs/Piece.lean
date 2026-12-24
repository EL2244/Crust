-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Params
import Rust.RimeWider.Funs.Wipe
import Rust.RimeWider.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::piece::add]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.add (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_add a b)
  let s ← lift (core.num.U32.wrapping_sub i mldsa.ring.Q)
  let i1 ← s >>> 31#i32
  let i2 ← lift (core.num.U32.wrapping_sub 0#u32 i1)
  let i3 ← core.hint.black_box i2
  let i4 ← lift (mldsa.ring.Q &&& i3)
  ok (core.num.U32.wrapping_add s i4)

/-- [rime_wider::piece::negate]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.negate (v : Std.U32) : Result Std.U32 := do
  let d ← lift (core.num.U32.wrapping_sub 0#u32 v)
  let i ← d >>> 31#i32
  let i1 ← lift (core.num.U32.wrapping_sub 0#u32 i)
  let i2 ← core.hint.black_box i1
  let i3 ← lift (mldsa.ring.Q &&& i2)
  ok (core.num.U32.wrapping_add d i3)

/-- [rime_wider::piece::add_turned]: loop body 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.add_turned_loop.body
  (x : Array Std.U32 256#usize) (e : Std.Usize) (up : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j + e
    let term ←
      if (i >= 256#usize) = up
      then do
           let i1 ← Array.index_usize x j
           piece.negate i1
      else Array.index_usize x j
    let i1 ← j + e
    let i2 ← i1 % 256#usize
    let i3 ← Array.index_usize out i2
    let i4 ← piece.add i3 term
    let i5 ← j + e
    let i6 ← i5 % 256#usize
    let a ← Array.update out i6 i4
    ok (cont (iter1, a))

/-- [rime_wider::piece::add_turned]: loop 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.add_turned_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize)
  (x : Array Std.U32 256#usize) (e : Std.Usize) (up : Bool) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => piece.add_turned_loop.body x e up iter1 out1)
    (iter, out)

/-- [rime_wider::piece::add_turned]:
    Source: 'rime-wider/src/piece.rs' -/
@[reducible]
def _root_.rime_wider.piece.add_turned
  (out : Array Std.U32 256#usize) (x : Array Std.U32 256#usize) (e : Std.Usize)
  (up : Bool) :
  Result (Array Std.U32 256#usize)
  := do
  piece.add_turned_loop { start := 0#usize, «end» := 256#usize } out x e up

/-- [rime_wider::piece::times_challenge]: loop body 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.times_challenge_loop.body
  (c : Array Std.U32 256#usize) (x : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let i ← Array.index_usize c e
    if i != 0#u32
    then
      let i1 ← Array.index_usize c e
      let out1 ← piece.add_turned out x e (i1 = 1#u32)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_wider::piece::times_challenge]: loop 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.times_challenge_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (x : Array Std.U32 256#usize) (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => piece.times_challenge_loop.body c x iter1 out1)
    (iter, out)

/-- [rime_wider::piece::times_challenge]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.times_challenge
  (c : Array Std.U32 256#usize) (x : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let out := Array.repeat 256#usize 0#u32
  piece.times_challenge_loop { start := 0#usize, «end» := 256#usize } c x out

/-- [rime_wider::piece::scale_by]: loop body 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.scale_by_loop.body
  (a : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let (a1, index_mut_back) ← Slice.index_mut_usize x l
    let a2 ← mldsa.ring.scale a1 a
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_wider::piece::scale_by]: loop 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.scale_by_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (a : Std.U32) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, x1) => piece.scale_by_loop.body a iter1 x1)
    (iter, x)

/-- [rime_wider::piece::scale_by]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.scale_by
  (x : Slice (Array Std.U32 256#usize)) (a : Std.U32) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len x
  piece.scale_by_loop { start := 0#usize, «end» := i } x a

/-- [rime_wider::piece::add_small]: loop body 1:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.add_small_loop0_loop0.body
  (v : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let a ← Slice.index_usize v l
    let i ← Array.index_usize a j
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let a1 ← Slice.index_usize x l
    let i2 ← Array.index_usize a1 j
    let i3 ← i2 + i1
    let (a2, index_mut_back) ← Slice.index_mut_usize x l
    let a3 ← Array.update a2 j i3
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_wider::piece::add_small]: loop 1:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.add_small_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (v : Slice (Array Std.I32 256#usize)) (l : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => piece.add_small_loop0_loop0.body v l iter1 x1)
    (iter, x)

/-- [rime_wider::piece::add_small]: loop body 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.add_small_loop0.body
  (v : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let x1 ←
      piece.add_small_loop0_loop0 { start := 0#usize, «end» := 256#usize } x v
        l
    ok (cont (iter1, x1))

/-- [rime_wider::piece::add_small]: loop 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.add_small_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (v : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => piece.add_small_loop0.body v iter1 x1)
    (iter, x)

/-- [rime_wider::piece::add_small]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.add_small
  (x : Slice (Array Std.I64 256#usize)) (v : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i ← params.L + params.K
  piece.add_small_loop0 { start := 0#usize, «end» := i } x v

/-- [rime_wider::piece::zero]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.zero
  : Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) := do
  let a := Array.repeat 256#usize 0#i32
  let i ← params.L + params.K
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
    I32.Insts.ZeroizeDefaultIsZeroes))) v

/-- [rime_wider::piece::draw]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.draw
  (shape : gauss.Shape) (blocks : Slice (Array Std.U8 136#usize)) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  let out ← piece.zero
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let ((one, two), split_at_mut_back) ←
    core.slice.Slice.split_at_mut s params.L
  let (good, one1, two1) ← gauss.Shape.sample shape blocks one two
  let s1 := split_at_mut_back (one1, two1)
  let v := deref_mut_back s1
  ok (v, good)

/-- [rime_wider::piece::piece]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.piece
  (shape : gauss.Shape) (seed : Slice Std.U8) (salt : Array Std.U8 64#usize)
  (place : Std.Usize) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  let i ← gauss.Shape.blocks shape
  let w ← hash.piece seed salt place i
  let s := alloc.vec.Vec.deref w
  piece.draw shape s

/-- [rime_wider::piece::piece_shape]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.piece_shape (row : params.Row) : Result gauss.Shape := do
  let p ← Array.index_usize row.piece 0#usize
  let p1 ← Array.index_usize row.piece 1#usize
  gauss.Shape.new p p1 params.L params.K

/-- [rime_wider::piece::zero_long]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.zero_long
  : Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) := do
  let a := Array.repeat 256#usize 0#i64
  let i ← params.L + params.K
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
    I64.Insts.ZeroizeDefaultIsZeroes))) v

/-- [rime_wider::piece::image]: loop body 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.image_loop.body
  (x : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v l
    let i ← params.L + l
    let a1 ← Slice.index_usize x i
    let a2 ← mldsa.ring.add_assign a a1
    let v1 := index_mut_back a2
    ok (cont (iter1, v1))

/-- [rime_wider::piece::image]: loop 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.image_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => piece.image_loop.body x iter1 v1)
    (iter, v)

/-- [rime_wider::piece::image]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.image
  (a : mldsa.ring.Matrix) (x : Slice (Array Std.U32 256#usize)) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 params.K
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U32 256#usize)) x { «end» := params.L }
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s2 ← mldsa.ring.Matrix.times a s s1
  let v1 := deref_mut_back s2
  let v2 ← piece.image_loop { start := 0#usize, «end» := params.K } x v1
  ok v2

/-- [rime_wider::piece::noise_shape]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.noise_shape (row : params.Row) : Result gauss.Shape := do
  let p ← Array.index_usize row.noise 0#usize
  let p1 ← Array.index_usize row.noise 1#usize
  gauss.Shape.new p p1 params.L params.K

/-- [rime_wider::piece::shape]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.shape
  (v : Array (Std.U64 × Std.U64) 2#usize) : Result gauss.Shape := do
  let p ← Array.index_usize v 0#usize
  let p1 ← Array.index_usize v 1#usize
  gauss.Shape.new p p1 params.L params.K

/-- [rime_wider::piece::reduce]: loop body 1:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.reduce_loop0_loop0.body
  (x : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) x l
    let i ← Array.index_usize a j
    let i1 ← mldsa.ring.reduce_signed i
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out l
    let a2 ← Array.update a1 j i1
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_wider::piece::reduce]: loop 1:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.reduce_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec (Array Std.I64 256#usize))
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) (l : Std.Usize)
  :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => piece.reduce_loop0_loop0.body x l iter1 out1)
    (iter, out)

/-- [rime_wider::piece::reduce]: loop body 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.reduce_loop0.body
  (x : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      piece.reduce_loop0_loop0 { start := 0#usize, «end» := 256#usize } x out l
    ok (cont (iter1, out1))

/-- [rime_wider::piece::reduce]: loop 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.reduce_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec (Array Std.I64 256#usize))
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => piece.reduce_loop0.body x iter1 out1)
    (iter, out)

/-- [rime_wider::piece::reduce]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.reduce
  (x : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i := alloc.vec.Vec.len x
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := alloc.vec.Vec.len x
  piece.reduce_loop0 { start := 0#usize, «end» := i1 } x out

/-- [rime_wider::piece::add_shifted]: loop body 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.add_shifted_loop0.body
  (x : Array Std.I64 256#usize) (e : Std.Usize) (sign : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize x j
    let i1 ← sign * i
    let i2 ← j + e
    let i3 ← Array.index_usize out i2
    let i4 ← i3 + i1
    let a ← Array.update out i2 i4
    ok (cont (iter1, a))

/-- [rime_wider::piece::add_shifted]: loop 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.add_shifted_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize)
  (x : Array Std.I64 256#usize) (e : Std.Usize) (sign : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => piece.add_shifted_loop0.body x e sign iter1 out1)
    (iter, out)

/-- [rime_wider::piece::add_shifted]: loop body 1:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.add_shifted_loop1.body
  (x : Array Std.I64 256#usize) (e : Std.Usize) (sign : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize x j
    let i1 ← sign * i
    let i2 ← j + e
    let i3 ← i2 - 256#usize
    let i4 ← Array.index_usize out i3
    let i5 ← i4 - i1
    let a ← Array.update out i3 i5
    ok (cont (iter1, a))

/-- [rime_wider::piece::add_shifted]: loop 1:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.add_shifted_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize)
  (x : Array Std.I64 256#usize) (e : Std.Usize) (sign : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => piece.add_shifted_loop1.body x e sign iter1 out1)
    (iter, out)

/-- [rime_wider::piece::add_shifted]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.add_shifted
  (out : Array Std.I64 256#usize) (x : Array Std.I64 256#usize) (e : Std.Usize)
  (sign : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  let i ← 256#usize - e
  let out1 ←
    piece.add_shifted_loop0 { start := 0#usize, «end» := i } out x e sign
  let i1 ← 256#usize - e
  piece.add_shifted_loop1 { start := i1, «end» := 256#usize } out1 x e sign

/-- [rime_wider::piece::shift_poly]: loop body 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.shift_poly_loop.body
  (c : Array Std.U32 256#usize) (x : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let i ← Array.index_usize c e
    if i = 1#u32
    then let out1 ← piece.add_shifted out x e 1#i64
         ok (cont (iter1, out1))
    else
      let i1 ← Array.index_usize c e
      if i1 != 0#u32
      then
        let out1 ← piece.add_shifted out x e (-1)#i64
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [rime_wider::piece::shift_poly]: loop 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.shift_poly_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (x : Array Std.I64 256#usize) (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => piece.shift_poly_loop.body c x iter1 out1)
    (iter, out)

/-- [rime_wider::piece::shift_poly]:
    Source: 'rime-wider/src/piece.rs' -/
@[reducible]
def _root_.rime_wider.piece.shift_poly
  (c : Array Std.U32 256#usize) (x : Array Std.I64 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  piece.shift_poly_loop { start := 0#usize, «end» := 256#usize } c x out

/-- [rime_wider::piece::shift]: loop body 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime_wider.piece.shift_loop.body
  (c : Array Std.U32 256#usize) (x : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) x l
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) out l
    let a2 ← piece.shift_poly c a a1
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_wider::piece::shift]: loop 0:
    Source: 'rime-wider/src/piece.rs' -/
@[rust_loop]
def _root_.rime_wider.piece.shift_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (x : alloc.vec.Vec (Array Std.I64 256#usize))
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, out1) => piece.shift_loop.body c x iter1 out1)
    (iter, out)

/-- [rime_wider::piece::shift]:
    Source: 'rime-wider/src/piece.rs' -/
def _root_.rime_wider.piece.shift
  (c : Array Std.U32 256#usize) (x : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let out ← piece.zero_long
  let i := alloc.vec.Vec.len x
  piece.shift_loop { start := 0#usize, «end» := i } c x out

end rime_wider
