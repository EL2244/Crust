-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
import Rust.RimeEarnedHeld.Funs.PiecesFamily
import Rust.RimeEarnedHeld.Funs.RimeWiderSrcSets
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pieces::shares::words]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.words_loop.body
  (v : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (x : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize v i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (IScalar.hcast .U32 i2)
    let a1 ← lift (core.num.U32.to_le_bytes i3)
    let s ← lift (Array.to_slice a1)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 x s
    ok (cont (iter1, v1))

/-- [rime_earned::pieces::shares::words]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.words_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (x : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, x1) => pieces.shares.words_loop.body v iter1 x1)
    (iter, x)

/-- [rime_earned::pieces::shares::words]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.words
  (v : Slice (Array Std.I32 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len v
  let i1 ← 1024#usize * i
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i1
  let x ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let i2 := Slice.len v
  let i3 ← 256#usize * i2
  pieces.shares.words_loop { start := 0#usize, «end» := i3 } v x

/-- [rime_earned::pieces::shares::shape]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.shape
  (row : params.Row) (v : Std.U64) : Result gauss.Shape := do
  let i ← v * row.p1
  let i1 ← v * row.p2
  let i2 ← params.Row.l1 row
  let i3 ← params.Row.k2 row
  gauss.Shape.new (i, 256#u64) (i1, 256#u64) i2 i3

/-- [rime_earned::pieces::shares::piece_shape]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.piece_shape (row : params.Row) : Result gauss.Shape := do
  pieces.shares.shape row row.gam

/-- [rime_earned::pieces::shares::gaussian]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.gaussian
  (row : params.Row) (shape : gauss.Shape)
  (blocks : Slice (Array Std.U8 136#usize))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#i32
  let i ← params.Row.l1 row
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let one ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#i32
  let i1 ← params.Row.k2 row
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 i1
  let two ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut one)
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut two)
  let (good, s2, s3) ← gauss.Shape.sample shape blocks s s1
  let i2 ← params.Row.l1 row
  let (s4, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.I32 256#usize))
      out { «end» := i2 }
  let v2 := deref_mut_back s2
  let s5 := alloc.vec.Vec.deref v2
  let s6 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 256#usize
      core.marker.CopyI32) s4 s5
  let out1 := index_mut_back s6
  let i3 ← params.Row.l1 row
  let (s7, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I32
      256#usize)) out1 { start := i3 }
  let v3 := deref_mut_back1 s3
  let s8 := alloc.vec.Vec.deref v3
  let s9 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 256#usize
      core.marker.CopyI32) s7 s8
  let b ← ct.open core.core.marker.CopyBool good
  let out2 := index_mut_back1 s9
  ok (b, out2)

/-- [rime_earned::pieces::shares::piece]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.piece
  (row : params.Row) (shape : gauss.Shape) (seed : Slice Std.U8)
  (salt : Array Std.U8 64#usize) (place : Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i ← gauss.Shape.blocks shape
  let w ← pieces.ramp.piece seed salt place i
  let s := alloc.vec.Vec.deref w
  pieces.shares.gaussian row shape s out

/-- [rime_earned::pieces::shares::add_whole]: loop body 1:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.add_whole_loop0_loop0.body
  (p : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let a ← Slice.index_usize sum l
    let i ← Array.index_usize a j
    let a1 ← Slice.index_usize p l
    let i1 ← Array.index_usize a1 j
    let i2 ← lift (core.num.I32.wrapping_add i1 512#i32)
    let i3 ← i2 >>> 10#i32
    let i4 ← lift (core.num.I32.wrapping_add i i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize sum l
    let a3 ← Array.update a2 j i4
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_earned::pieces::shares::add_whole]: loop 1:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.add_whole_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize)) (p : Slice (Array Std.I32 256#usize))
  (l : Std.Usize) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => pieces.shares.add_whole_loop0_loop0.body p l iter1
      sum1)
    (iter, sum)

/-- [rime_earned::pieces::shares::add_whole]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.add_whole_loop0.body
  (p : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let sum1 ←
      pieces.shares.add_whole_loop0_loop0
        { start := 0#usize, «end» := 256#usize } sum p l
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::shares::add_whole]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.add_whole_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize)) (p : Slice (Array Std.I32 256#usize))
  :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => pieces.shares.add_whole_loop0.body p iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::shares::add_whole]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.add_whole
  (sum : Slice (Array Std.I32 256#usize)) (p : Slice (Array Std.I32 256#usize))
  :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len sum
  pieces.shares.add_whole_loop0 { start := 0#usize, «end» := i } sum p

/-- [rime_earned::pieces::shares::add_weighted]: loop body 1:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.add_weighted_loop0_loop0.body
  (weight : Std.I64) (p : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let a ← Slice.index_usize sum l
    let i ← Array.index_usize a j
    let a1 ← Slice.index_usize p l
    let i1 ← Array.index_usize a1 j
    let i2 ← lift (core.convert.num.FromI64I32.from i1)
    let i3 ← lift (core.num.I64.wrapping_mul weight i2)
    let i4 ← lift (core.num.I64.wrapping_add i i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize sum l
    let a3 ← Array.update a2 j i4
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_earned::pieces::shares::add_weighted]: loop 1:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.add_weighted_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) (weight : Std.I64)
  (p : Slice (Array Std.I32 256#usize)) (l : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sum1) => pieces.shares.add_weighted_loop0_loop0.body weight p
      l iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::shares::add_weighted]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.add_weighted_loop0.body
  (weight : Std.I64) (p : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let sum1 ←
      pieces.shares.add_weighted_loop0_loop0
        { start := 0#usize, «end» := 256#usize } sum weight p l
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::shares::add_weighted]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.add_weighted_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) (weight : Std.I64)
  (p : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sum1) => pieces.shares.add_weighted_loop0.body weight p iter1
      sum1)
    (iter, sum)

/-- [rime_earned::pieces::shares::add_weighted]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.add_weighted
  (sum : Slice (Array Std.I64 256#usize)) (weight : Std.I64)
  (p : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i := Slice.len sum
  pieces.shares.add_weighted_loop0 { start := 0#usize, «end» := i } sum weight
    p

/-- [rime_earned::pieces::shares::put_digest]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.put_digest
  (v : Slice (Array Std.I32 256#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 118#u8, 101#u8, 99#u8, 116#u8, 111#u8, 114#u8 ]))
  let f ← frame.h s
  let w ← pieces.shares.words v
  let s1 := alloc.vec.Vec.deref w
  let f1 ← frame.Framed.part f s1
  let w1 ← frame.Framed.secret 32#usize f1
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2

/-- [rime_earned::pieces::shares::common]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.common_loop.body
  (held : Slice Std.U64) (seeds : Slice Std.U8) (g : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize held a
    let i1 ← lift (i &&& g)
    if i1 = g
    then
      let i2 ← 32#usize * a
      let i3 ← 32#usize * a
      let i4 ← i3 + 32#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds
          { start := i2, «end» := i4 }
      let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, v))
    else ok (cont (iter1, out))

/-- [rime_earned::pieces::shares::common]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.common_loop
  (iter : core.ops.range.Range Std.Usize) (held : Slice Std.U64)
  (seeds : Slice Std.U8) (g : Std.U64)
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => pieces.shares.common_loop.body held seeds g iter1
      out1)
    (iter, out)

/-- [rime_earned::pieces::shares::common]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.common
  (row : params.Row) (held : Slice Std.U64) (seeds : Slice Std.U8)
  (g : Std.U64) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i ← pieces.family.size g
  let i1 ← row.n - i
  let i2 ← params.Row.holders row
  let i3 ← pieces.family.size g
  let i4 ← i2 - i3
  let count ← pieces.family.choose i1 i4
  let i5 ← 32#usize * count
  let v := alloc.vec.Vec.with_capacity Std.U8 i5
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i6 := Slice.len held
  pieces.shares.common_loop { start := 0#usize, «end» := i6 } held seeds g out

/-- [rime_earned::pieces::shares::rounded]: loop body 1:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.rounded_loop0_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (den : Std.I64) (inv : Std.U128)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize x l
    let i ← Array.index_usize a j
    let i1 ← den / 2#i64
    let i2 ← den <<< 30#i32
    let i3 ← i1 + i2
    let i4 ← lift (core.num.I64.wrapping_add i i3)
    let lifted ← lift (IScalar.hcast .U64 i4)
    let i5 ← lifted >>> 12#i32
    let i6 ← test.over i5 inv
    let i7 ← lift (UScalar.hcast .I32 i6)
    let i8 ← 1#i32 <<< 30#i32
    let i9 ← lift (core.num.I32.wrapping_sub i7 i8)
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out l
    let a2 ← Array.update a1 j i9
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::pieces::shares::rounded]: loop 1:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.rounded_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (den : Std.I64) (inv : Std.U128)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (l : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => pieces.shares.rounded_loop0_loop0.body x den inv l
      iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::shares::rounded]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.rounded_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (den : Std.I64) (inv : Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      pieces.shares.rounded_loop0_loop0
        { start := 0#usize, «end» := 256#usize } x den inv out l
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::shares::rounded]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.rounded_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (den : Std.I64) (inv : Std.U128)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => pieces.shares.rounded_loop0.body x den inv iter1
      out1)
    (iter, out)

/-- [rime_earned::pieces::shares::rounded]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.rounded
  (row : params.Row) (x : Slice (Array Std.I64 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let i ← params.Row.den row
  let den ← lift (UScalar.hcast .I64 i)
  let i1 ← params.Row.odd row
  let inv ← test.inverse i1
  let a := Array.repeat 256#usize 0#i32
  let i2 := Slice.len x
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i2
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i3 := Slice.len x
  pieces.shares.rounded_loop0 { start := 0#usize, «end» := i3 } x den inv out

/-- [rime_earned::pieces::shares::shapes]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.shapes_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec gauss.Shape) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    gauss.Shape)) (alloc.vec.Vec gauss.Shape))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s1 =>
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Size)
        v1 s1
    let s3 ←
      pieces.shares.shape
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } s2.v
    let out1 ← alloc.vec.Vec.push out s3
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::shares::shapes]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.shapes_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (out : alloc.vec.Vec gauss.Shape) :
  Result (alloc.vec.Vec gauss.Shape)
  := do
  loop
    (fun (iter1, out1) => pieces.shares.shapes_loop.body i k s i1 i2 i3 i4 i5
      i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24
      i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42
      i43 i44 i45 i46 v v1 iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::shares::shapes]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.shapes
  (row : params.Row) : Result (alloc.vec.Vec gauss.Shape) := do
  let i := alloc.vec.Vec.len row.sizes
  let i1 ← 1#usize + i
  let out := alloc.vec.Vec.with_capacity gauss.Shape i1
  let s ← pieces.shares.piece_shape row
  let out1 ← alloc.vec.Vec.push out s
  let i2 := alloc.vec.Vec.len row.sizes
  pieces.shares.shapes_loop { start := 0#usize, «end» := i2 } row.number
    row.kind row.set row.t row.n row.h row.b1 row.bw row.ba row.bb row.l0 
    row.l row.ratio row.fine row.m row.hw row.ha row.hb row.cw row.ca 
    row.cb row.d0 row.cap row.s0 row.ng row.nk row.listed row.peak row.squares
    row.k row.price row.ceiling row.lm row.x1 row.x2 row.p1 row.p2 row.gam
    row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr row.fm row.fe row.nc 
    row.lv row.dl row.counts row.sizes out1

/-- [rime_earned::pieces::shares::shape_of]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.shape_of_loop.body
  (v : alloc.vec.Vec params.Size) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Size) v
        s
    if s1.k = k
    then let found1 ← s + 1#usize
         ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [rime_earned::pieces::shares::shape_of]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.shape_of_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec params.Size)
  (k : Std.Usize) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => pieces.shares.shape_of_loop.body v k iter1 found1)
    (iter, found)

/-- [rime_earned::pieces::shares::shape_of]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.shape_of
  (row : params.Row) (k : Std.Usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len row.sizes
  pieces.shares.shape_of_loop { start := 0#usize, «end» := i } row.sizes k
    0#usize

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::draw]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.draw
  (self : pieces.shares.Shares) (row : params.Row) (a : Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  if a < self.held
  then
    let v := self.seeds
    let i ← 32#usize * a
    let i1 ← 32#usize * a
    let i2 ← i1 + 32#usize
    let seed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i, «end» := i2 }
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
        self.shapes 0#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.places a
    pieces.shares.piece row s seed self.salt i3 out
  else
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.sets a
    let i1 ← pieces.family.size i
    let i2 ← pieces.shares.shape_of row i1
    let shape ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
        self.shapes i2
    let v := self.seeds
    let s := alloc.vec.Vec.deref v
    let i3 ← 32#usize * a
    let key ← capped.wipe.cut 32#usize s i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.places a
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← gauss.Shape.blocks shape
    let w ← pieces.ramp.noise key self.salt i5 i6
    let s1 := alloc.vec.Vec.deref w
    pieces.shares.gaussian row shape s1 out

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::vector]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.vector
  (self : pieces.shares.Shares) (row : params.Row) (a : Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let v := self.kept
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then pieces.shares.Shares.draw self row a out
  else
    let i := Slice.len out
    let i1 ← i * a
    let i2 := Slice.len out
    let i3 ← a + 1#usize
    let i4 ← i2 * i3
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.I32 256#usize)) v { start := i1, «end» := i4 }
    let out1 ←
      core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 256#usize
        core.marker.CopyI32) out s
    ok (true, out1)

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::derive_groups]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.Shares.derive_groups_loop.body
  (v : alloc.vec.Vec Std.U64) (i : Std.Usize) (row : params.Row)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some a =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v a
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) v { «end» := i }
    let s1 := alloc.vec.Vec.deref w
    let w1 ← pieces.shares.common row s s1 g
    let s2 := alloc.vec.Vec.deref w1
    let key ← pieces.ramp.group_key g s2
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) key ()
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 w s3
    ok (cont (iter1, v1))

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::derive_groups]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.Shares.derive_groups_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (row : params.Row) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, w1) => pieces.shares.Shares.derive_groups_loop.body v i row
      iter1 w1)
    (iter, w)

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::derive_groups]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.derive_groups
  (self : pieces.shares.Shares) (row : params.Row) :
  Result pieces.shares.Shares
  := do
  let i := alloc.vec.Vec.len self.sets
  let w ←
    pieces.shares.Shares.derive_groups_loop { start := self.held, «end» := i }
      self.sets self.seeds self.held row
  ok { self with seeds := w }

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::derive_pairs]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.Shares.derive_pairs_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (gid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.U16)
  (self : pieces.shares.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × pieces.shares.Shares)
    pieces.shares.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done self)
  | some l =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) self.sets { «end» := self.held }
    let v2 := self.seeds
    let s2 := alloc.vec.Vec.deref v2
    let i47 ← pieces.sets.one self.i
    let i48 ← pieces.sets.one l
    let i49 ← lift (i47 ||| i48)
    let both ←
      pieces.shares.common
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } s1 s2 i49
    let (low, high) ← if self.i < l
                      then ok (self.i, l)
                      else ok (l, self.i)
    let s3 ←
      lift (Array.to_slice
        (Array.make 4#usize [ 112#u8, 97#u8, 105#u8, 114#u8 ]))
    let f ← frame.h s3
    let s4 ← lift (Array.to_slice gid)
    let f1 ← frame.Framed.part f s4
    let f2 ← frame.Framed.word f1 low
    let f3 ← frame.Framed.word f2 high
    let s5 := alloc.vec.Vec.deref both
    let x ← frame.Framed.part f3 s5
    let v3 := self.pairs
    let w ← frame.Framed.secret 32#usize x
    let s6 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s6
    ok (cont (iter1, { self with pairs := v4 }))

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::derive_pairs]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.Shares.derive_pairs_loop
  (iter : core.ops.range.Range Std.U16) (self : pieces.shares.Shares)
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (gid : Array Std.U8 64#usize) :
  Result pieces.shares.Shares
  := do
  loop
    (fun (iter1, self1) => pieces.shares.Shares.derive_pairs_loop.body i k s i1
      i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21
      i22 i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39
      i40 i41 i42 i43 i44 i45 i46 v v1 gid iter1 self1)
    (iter, self)

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::derive_pairs]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.derive_pairs
  (self : pieces.shares.Shares) (row : params.Row)
  (gid : Array Std.U8 64#usize) :
  Result pieces.shares.Shares
  := do
  let i ← lift (UScalar.cast .U16 row.n)
  let i1 ← i + 1#u16
  pieces.shares.Shares.derive_pairs_loop { start := 1#u16, «end» := i1 } self
    row.number row.kind row.set row.t row.n row.h row.b1 row.bw row.ba 
    row.bb row.l0 row.l row.ratio row.fine row.m row.hw row.ha row.hb 
    row.cw row.ca row.cb row.d0 row.cap row.s0 row.ng row.nk row.listed
    row.peak row.squares row.k row.price row.ceiling row.lm row.x1 row.x2
    row.p1 row.p2 row.gam row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr 
    row.fm row.fe row.nc row.lv row.dl row.counts row.sizes gid

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::keep_all]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.Shares.keep_all_loop.body
  (self : pieces.shares.Shares) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (iter : core.ops.range.Range Std.Usize)
  (good : Bool)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (kept : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))) (Bool ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, kept))
  | some a =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let (b, s2) ←
      pieces.shares.Shares.draw self
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } a s1
    let v2 := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref v2
    let v3 ←
      alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
        core.clone.CloneI32) kept s3
    ok (cont (iter1, good && b, v2, v3))

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::keep_all]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.Shares.keep_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.shares.Shares)
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size) (good : Bool)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (kept : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (Bool × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  loop
    (fun (iter1, good1, x1, kept1) => pieces.shares.Shares.keep_all_loop.body
      self i k s i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18
      i19 i20 i21 i22 i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36
      i37 i38 i39 i40 i41 i42 i43 i44 i45 i46 v v1 iter1 good1 x1 kept1)
    (iter, good, x, kept)

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::keep_all]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.keep_all
  (self : pieces.shares.Shares) (row : params.Row) :
  Result (Bool × pieces.shares.Shares)
  := do
  let (self1, count) ←
    if row.nc > 0#u64
    then let i := alloc.vec.Vec.len self.sets
         ok (self, i)
    else ok (self, 0#usize)
  let a := Array.repeat 256#usize 0#i32
  let i ← params.Row.both row
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let x ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 ← params.Row.both row
  let i2 ← i1 * count
  let v1 := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) i2
  let kept ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  let (good, kept1) ←
    pieces.shares.Shares.keep_all_loop { start := 0#usize, «end» := count }
      self1 row.number row.kind row.set row.t row.n row.h row.b1 row.bw 
      row.ba row.bb row.l0 row.l row.ratio row.fine row.m row.hw row.ha 
      row.hb row.cw row.ca row.cb row.d0 row.cap row.s0 row.ng row.nk
      row.listed row.peak row.squares row.k row.price row.ceiling row.lm 
      row.x1 row.x2 row.p1 row.p2 row.gam row.nb1 row.nb2 row.chi row.a1 
      row.a2 row.nr row.fm row.fe row.nc row.lv row.dl row.counts row.sizes
      true x kept
  ok (good, { self1 with kept := kept1 })

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::digests]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.Shares.digests_loop.body
  (i : Std.U16) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (i1 : Std.Usize) (v2 : alloc.vec.Vec gauss.Shape)
  (w1 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w5 : capped.wipe.Wiped (Array Std.U8 32#usize)) (row : params.Row)
  (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    (capped.wipe.Wiped (alloc.vec.Vec Std.U8))) ((capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some a1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let (b, s1) ←
      pieces.shares.Shares.vector
        {
          i,
          salt := a,
          sets := v,
          places := v1,
          seeds := w,
          held := i1,
          shapes := v2,
          kept := w1,
          own := w2,
          pairs := w3,
          «seal» := w4,
          short := w5
        } row a1 s
    let v3 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref v3
    let v4 ← pieces.shares.put_digest s2 out
    ok (cont (iter1, good && b, v3, v4))

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::digests]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.Shares.digests_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U16)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (i1 : Std.Usize) (v2 : alloc.vec.Vec gauss.Shape)
  (w1 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w5 : capped.wipe.Wiped (Array Std.U8 32#usize)) (row : params.Row)
  (good : Bool)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, good1, x1, out1) => pieces.shares.Shares.digests_loop.body i a
      v v1 w i1 v2 w1 w2 w3 w4 w5 row iter1 good1 x1 out1)
    (iter, good, x, out)

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::digests]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.digests
  (self : pieces.shares.Shares) (row : params.Row) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec Std.U8)) × Bool)
  := do
  let count := alloc.vec.Vec.len self.sets
  let a := Array.repeat 256#usize 0#i32
  let i ← params.Row.both row
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let x ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 ← 32#usize * count
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  pieces.shares.Shares.digests_loop { start := 0#usize, «end» := count } 
    self.i self.salt self.sets self.places self.seeds self.held self.shapes
    self.kept self.own self.pairs self.seal self.short row true x out

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::derive]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.derive
  (g : group.Group) (salt : Array Std.U8 64#usize) (i : Std.U16)
  (seeds : Slice Std.U8) :
  Result pieces.shares.Shares
  := do
  let holders ← pieces.family.holders g.row
  let groups1 ← pieces.family.groups g.row
  let s := alloc.vec.Vec.deref holders
  let i1 ← pieces.sets.one i
  let places ← pieces.sets.holding s i1
  let s1 := alloc.vec.Vec.deref groups1
  let i2 ← pieces.sets.one i
  let own ← pieces.sets.holding s1 i2
  let held := alloc.vec.Vec.len places
  let s2 := alloc.vec.Vec.deref holders
  let s3 := alloc.vec.Vec.deref places
  let sets ← pieces.family.pick s2 s3
  let s4 := alloc.vec.Vec.deref groups1
  let s5 := alloc.vec.Vec.deref own
  let v ← pieces.family.pick s4 s5
  let s6 := alloc.vec.Vec.deref v
  let sets1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 sets s6
  let s7 := alloc.vec.Vec.deref own
  let places1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize places s7
  let i3 := alloc.vec.Vec.len sets1
  let i4 ← 32#usize * i3
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i4
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ← pieces.shares.shapes g.row
  let w1 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (Array Std.I32
      256#usize))
  let s8 ←
    lift (Array.to_slice (Array.make 3#usize [ 111#u8, 119#u8, 110#u8 ]))
  let f ← frame.h s8
  let s9 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s9
  let f2 ← frame.Framed.word f1 i
  let f3 ← frame.Framed.part f2 seeds
  let w2 ← frame.Framed.secret 32#usize f3
  let i5 ← 32#usize * g.row.n
  let v3 := alloc.vec.Vec.with_capacity Std.U8 i5
  let w3 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v3
  let a := Array.repeat 32#usize 0#u8
  let w4 ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 := Array.repeat 32#usize 0#u8
  let w5 ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 w seeds
  let s10 ←
    pieces.shares.Shares.derive_groups
      {
        i,
        salt,
        sets := sets1,
        places := places1,
        seeds := v4,
        held,
        shapes := v2,
        kept := w1,
        own := w2,
        pairs := w3,
        «seal» := w4,
        short := w5
      } g.row
  pieces.shares.Shares.derive_pairs s10 g.row g.gid

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::brief]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.brief
  (self : pieces.shares.Shares) (g : group.Group) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 97#u8, 105#u8, 114#u8, 101#u8, 100#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 self.i
  let v := self.pairs
  let s2 := alloc.vec.Vec.deref v
  let f3 ← frame.Framed.part f2 s2
  let v1 ← params.Row.record g.row
  let s3 := alloc.vec.Vec.deref v1
  let f4 ← frame.Framed.part f3 s3
  frame.Framed.secret 32#usize f4

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::lists]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.Shares.lists_loop.body
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v a
    let a1 ← lift (core.num.U64.to_le_bytes i)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        a
    let i2 ← lift (UScalar.cast .U64 i1)
    let a2 ← lift (core.num.U64.to_le_bytes i2)
    let s1 ← lift (Array.to_slice a2)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::lists]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.Shares.lists_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pieces.shares.Shares.lists_loop.body v v1 iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::lists]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.lists
  (self : pieces.shares.Shares) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (UScalar.cast .U64 self.held)
  let a ← lift (core.num.U64.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i1 := alloc.vec.Vec.len self.sets
  pieces.shares.Shares.lists_loop { start := 0#usize, «end» := i1 } self.sets
    self.places out

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::held]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.impl.held
  (self : pieces.shares.Shares) (g : group.Group)
  (kept : Slice (Array Std.I32 256#usize)) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 104#u8, 101#u8, 108#u8, 100#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 self.i
  let s2 ← lift (Array.to_slice self.salt)
  let f3 ← frame.Framed.part f2 s2
  let a := self.own
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f4 ← frame.Framed.part f3 s3
  let v := self.pairs
  let s4 := alloc.vec.Vec.deref v
  let x ← frame.Framed.part f4 s4
  let v1 := self.seeds
  let s5 := alloc.vec.Vec.deref v1
  let f5 ← frame.Framed.part x s5
  let w ← pieces.shares.words kept
  let s6 := alloc.vec.Vec.deref w
  let f6 ← frame.Framed.part f5 s6
  let v2 ← pieces.shares.Shares.lists self
  let s7 := alloc.vec.Vec.deref v2
  let f7 ← frame.Framed.part f6 s7
  let v3 ← params.Row.record g.row
  let s8 := alloc.vec.Vec.deref v3
  let f8 ← frame.Framed.part f7 s8
  frame.Framed.secret 32#usize f8

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::holds]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.holds
  (self : pieces.shares.Shares) (g : group.Group) : Result Bool := do
  let v := self.kept
  let s := alloc.vec.Vec.deref v
  let w ← pieces.shares.Shares.impl.held self g s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let a := self.seal
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  capped.wipe.same s1 s2

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::new]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.new
  (g : group.Group) (salt : Array Std.U8 64#usize) (i : Std.U16)
  (seed : Array Std.U8 64#usize) (seeds : Slice Std.U8) :
  Result (core.result.Result (pieces.shares.Shares × (capped.wipe.Wiped (Array
    Std.U8 64#usize))) Abort)
  := do
  let s ← pieces.shares.Shares.derive g salt i seeds
  let (kept, s1) ← pieces.shares.Shares.keep_all s g.row
  let g1 ← core.hint.black_box g
  let a ← core.hint.black_box salt
  let i1 ← core.hint.black_box i
  let s2 ← core.hint.black_box seeds
  let twin ← pieces.shares.Shares.derive g1 a i1 s2
  let v := s1.kept
  let s3 := alloc.vec.Vec.deref v
  let w ← pieces.shares.Shares.impl.held twin g s3
  let w1 ← pieces.shares.Shares.brief twin g
  let (digests, good) ←
    pieces.shares.Shares.digests { s1 with «seal» := w, short := w1 } g.row
  if kept
  then
    if good
    then
      let b ← pieces.shares.Shares.holds { s1 with «seal» := w, short := w1 } g
      if b
      then
        let s4 ←
          lift (Array.to_slice
            (Array.make 5#usize [ 100#u8, 114#u8, 97#u8, 119#u8, 110#u8 ]))
        let f ← frame.h s4
        let s5 ← lift (Array.to_slice seed)
        let f1 ← frame.Framed.part f s5
        let f2 ← frame.Framed.word f1 i
        let s6 ← lift (Array.to_slice g.gid)
        let f3 ← frame.Framed.part f2 s6
        let s7 := alloc.vec.Vec.deref digests
        let f4 ← frame.Framed.part f3 s7
        let w2 ← frame.Framed.secret 64#usize f4
        ok (core.result.Result.Ok ({ s1 with «seal» := w, short := w1 }, w2))
      else ok (core.result.Result.Err Abort.Fault)
    else ok (core.result.Result.Err Abort.Fault)
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::paired]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.paired
  (self : pieces.shares.Shares) (g : group.Group) (i : Std.U16) :
  Result Bool
  := do
  if i = self.i
  then
    let w ← pieces.shares.Shares.brief self g
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let a := self.short
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    capped.wipe.same s s1
  else ok false

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::own]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.impl.own
  (self : pieces.shares.Shares) : Result (Array Std.U8 32#usize) := do
  let a := self.own
  ok a

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::pair]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.pair
  (self : pieces.shares.Shares) (l : Std.U16) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let v := self.pairs
  let s := alloc.vec.Vec.deref v
  let i ← lift (core.convert.num.FromUsizeU16.from l)
  let i1 ← i - 1#usize
  let i2 ← 32#usize * i1
  capped.wipe.cut 32#usize s i2

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::weight]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.weight
  (self : pieces.shares.Shares) (row : params.Row) (weights : Slice Std.I64)
  (a : Std.Usize) (set : Std.U64) :
  Result Std.I64
  := do
  if a < self.held
  then
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.sets a
    let i1 ← lift (i &&& set)
    let i2 ← pieces.family.size i1
    Slice.index_usize weights i2
  else
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.sets a
    pieces.family.noise_weight row i set

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::sums]: loop body 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.shares.Shares.sums_loop.body
  (i : Std.U16) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (i1 : Std.Usize) (v2 : alloc.vec.Vec gauss.Shape)
  (w1 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w5 : capped.wipe.Wiped (Array Std.U8 32#usize)) (row : params.Row)
  (set : Std.U64) (weights : alloc.vec.Vec Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (good : Bool)
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (w7 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) (Bool × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, w6, w7))
  | some a1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let (b, s1) ←
      pieces.shares.Shares.vector
        {
          i,
          salt := a,
          sets := v,
          places := v1,
          seeds := w,
          held := i1,
          shapes := v2,
          kept := w1,
          own := w2,
          pairs := w3,
          «seal» := w4,
          short := w5
        } row a1 s
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut w6)
    let s3 := alloc.vec.Vec.deref weights
    let i2 ←
      pieces.shares.Shares.weight
        {
          i,
          salt := a,
          sets := v,
          places := v1,
          seeds := w,
          held := i1,
          shapes := v2,
          kept := w1,
          own := w2,
          pairs := w3,
          «seal» := w4,
          short := w5
        } row s3 a1 set
    let v3 := deref_mut_back s1
    let s4 := alloc.vec.Vec.deref v3
    let s5 ← pieces.shares.add_weighted s2 i2 s4
    if a1 < i1
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
          a1
      let i4 ← lift (i3 &&& set)
      let i5 ← pieces.family.least i4
      if i5 = i
      then
        let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut w7)
        let s7 := alloc.vec.Vec.deref v3
        let s8 ← pieces.shares.add_whole s6 s7
        let v4 := deref_mut_back2 s8
        let v5 := deref_mut_back1 s5
        ok (cont (iter1, v3, good && b, v5, v4))
      else
        let v4 := deref_mut_back1 s5
        ok (cont (iter1, v3, good && b, v4, w7))
    else let v4 := deref_mut_back1 s5
         ok (cont (iter1, v3, good && b, v4, w7))

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::sums]: loop 0:
    Source: 'rime-earned/src/pieces/shares.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.shares.Shares.sums_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U16)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (i1 : Std.Usize) (v2 : alloc.vec.Vec gauss.Shape)
  (w1 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w5 : capped.wipe.Wiped (Array Std.U8 32#usize)) (row : params.Row)
  (set : Std.U64) (weights : alloc.vec.Vec Std.I64)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (good : Bool)
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (w7 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (Bool × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
    × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  loop
    (fun (iter1, x1, good1, w8, w9) => pieces.shares.Shares.sums_loop.body i a
      v v1 w i1 v2 w1 w2 w3 w4 w5 row set weights iter1 x1 good1 w8 w9)
    (iter, x, good, w6, w7)

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::sums]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.sums
  (self : pieces.shares.Shares) (row : params.Row) (set : Std.U64) :
  Result (signer.Formed × Bool)
  := do
  let weights ← pieces.family.piece_weights row
  let a := Array.repeat 256#usize 0#i32
  let i ← params.Row.both row
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let x ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#i64
  let i1 ← params.Row.both row
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 i1
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v1
  let a2 := Array.repeat 256#usize 0#i32
  let i2 ← params.Row.l1 row
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a2 i2
  let w1 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v2
  let i3 := alloc.vec.Vec.len self.sets
  let (good, w2, w3) ←
    pieces.shares.Shares.sums_loop { start := 0#usize, «end» := i3 } 
      self.i self.salt self.sets self.places self.seeds self.held self.shapes
      self.kept self.own self.pairs self.seal self.short row set weights x true
      w w1
  ok ({ rest := w2, answer := w3 }, good)

/-- [rime_earned::pieces::shares::{rime_earned::pieces::shares::Shares}::form]:
    Source: 'rime-earned/src/pieces/shares.rs' -/
def _root_.rime_earned.pieces.shares.Shares.form
  (self : pieces.shares.Shares) (g : group.Group) (i : Std.U16) (set : Std.U64)
  :
  Result (core.result.Result signer.Formed Abort)
  := do
  if i != self.i
  then ok (core.result.Result.Err Abort.Nobody)
  else
    let b ← pieces.shares.Shares.holds self g
    if b
    then
      let (out, good) ← pieces.shares.Shares.sums self g.row set
      if good
      then
        if g.row.nc > 0#u64
        then ok (core.result.Result.Ok out)
        else
          let v := out.rest
          let s := alloc.vec.Vec.deref v
          let b1 ← test.in_range g.row s
          let b2 ← ct.open core.core.marker.CopyBool b1
          if b2
          then ok (core.result.Result.Ok out)
          else ok (core.result.Result.Err Abort.Nobody)
      else ok (core.result.Result.Err Abort.Nobody)
    else ok (core.result.Result.Err Abort.Nobody)

end rime_earned
