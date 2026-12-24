-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::fixed_set::piece::TRIES]
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.fixed_set.piece.TRIES : Std.U8 := 64#u8

/-- [rime_earned::fixed_set::piece::image_len]:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
def _root_.rime_earned.fixed_set.piece.image_len (row : params.Row) : Result Std.Usize := do
  let i ← params.Row.k2 row
  736#usize * i

/-- [rime_earned::fixed_set::piece::others]:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
def _root_.rime_earned.fixed_set.piece.others
  (t : Std.Usize) (i : Std.U16) : Result (alloc.vec.Vec Std.U8) := do
  let i1 ← 1#u64 <<< t
  let i2 ← i1 - 1#u64
  let i3 ← i - 1#u16
  let i4 ← 1#u64 <<< i3
  let set ← lift (i2 ^^^ i4)
  let a ← lift (core.num.U64.to_le_bytes set)
  let i5 ← core.num.Usize.div_ceil t 8#usize
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := i5 }
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [rime_earned::fixed_set::piece::shape]:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
def _root_.rime_earned.fixed_set.piece.shape (row : params.Row) : Result gauss.Shape := do
  let i ← params.Row.l1 row
  let i1 ← params.Row.k2 row
  gauss.Shape.new (row.x1, 1#u64) (row.x2, 1#u64) i i1

/-- [rime_earned::fixed_set::piece::piece_key]:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
def _root_.rime_earned.fixed_set.piece.piece_key
  (row : params.Row) (seed : Slice Std.U8) (sid : Array Std.U8 64#usize)
  (set : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        112#u8, 105#u8, 101#u8, 99#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8
        ]))
  let f ← frame.hr row.set s
  let f1 ← frame.Framed.part f seed
  let s1 ← lift (Array.to_slice sid)
  let f2 ← frame.Framed.part f1 s1
  let f3 ← frame.Framed.part f2 set
  frame.Framed.secret 32#usize f3

/-- [rime_earned::fixed_set::piece::check_label]:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
def _root_.rime_earned.fixed_set.piece.check_label
  (row : params.Row) (sid : Array Std.U8 64#usize) (set : Slice Std.U8)
  (r : Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 99#u8, 104#u8, 101#u8, 99#u8, 107#u8 ]))
  let f ← frame.hr row.set s
  let s1 ← lift (Array.to_slice sid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.part f1 set
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ r ]))
  let f3 ← frame.Framed.part f2 s2
  frame.Framed.public 64#usize f3

/-- [rime_earned::fixed_set::piece::draw]:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
def _root_.rime_earned.fixed_set.piece.draw
  (row : params.Row) (shape : gauss.Shape) (key : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (set : Slice Std.U8) (r : Std.U8) :
  Result (Option (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 105#u8, 101#u8, 99#u8, 101#u8 ]))
  let f ← frame.hr row.set s
  let s1 ← lift (Array.to_slice sid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.part f1 set
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ r ]))
  let f3 ← frame.Framed.part f2 s2
  let label ← frame.Framed.public 64#usize f3
  let a := Array.repeat 136#usize 0#u8
  let i ← gauss.Shape.blocks shape
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      i
  let blocks ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
  let s4 ← capped.hash.f key frame.PIECE 0#u32 label s3
  let a1 := Array.repeat 256#usize 0#i32
  let i1 ← params.Row.l1 row
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 i1
  let one ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  let a2 := Array.repeat 256#usize 0#i32
  let i2 ← params.Row.k2 row
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a2 i2
  let two ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v2
  let v3 := deref_mut_back s4
  let s5 := alloc.vec.Vec.deref v3
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut one)
  let (s7, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut two)
  let (good, s8, s9) ← gauss.Shape.sample shape s5 s6 s7
  let i3 ← params.Row.both row
  let v4 := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) i3
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v4
  let v5 := deref_mut_back1 s8
  let s10 := alloc.vec.Vec.deref v5
  let v6 ←
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
      core.clone.CloneI32) out s10
  let v7 := deref_mut_back2 s9
  let s11 := alloc.vec.Vec.deref v7
  let v8 ←
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
      core.clone.CloneI32) v6 s11
  let b ← ct.open core.core.marker.CopyBool good
  if b
  then ok (some v8)
  else ok none

/-- [rime_earned::fixed_set::piece::key_part]: loop body 1:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.piece.key_part_loop0_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (first : Std.Usize) (l : Std.Usize)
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
  | some j =>
    let a ← Slice.index_usize x l
    let i ← Array.index_usize a j
    let i1 ← i >>> 10#i32
    let i2 ← l - first
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out i2
    let a2 ← Array.update a1 j i1
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::fixed_set::piece::key_part]: loop 1:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.piece.key_part_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (first : Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (l : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => fixed_set.piece.key_part_loop0_loop0.body x first l
      iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::piece::key_part]: loop body 0:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.piece.key_part_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (first : Std.Usize)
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
      fixed_set.piece.key_part_loop0_loop0
        { start := 0#usize, «end» := 256#usize } x first out l
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::piece::key_part]: loop 0:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.piece.key_part_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (first : Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => fixed_set.piece.key_part_loop0.body x first iter1
      out1)
    (iter, out)

/-- [rime_earned::fixed_set::piece::key_part]:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
def _root_.rime_earned.fixed_set.piece.key_part
  (x : Slice (Array Std.I32 256#usize)) (first : Std.Usize) («end» : Std.Usize)
  :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#i32
  let i ← «end» - first
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  fixed_set.piece.key_part_loop0 { start := first, «end» } x first out

/-- [rime_earned::fixed_set::piece::lift]: loop body 0:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.piece.lift_loop.body
  (s : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize s l
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out l
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_earned::fixed_set::piece::lift]: loop 0:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.piece.lift_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice (Array Std.I32 256#usize))
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => fixed_set.piece.lift_loop.body s iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::piece::lift]:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
def _root_.rime_earned.fixed_set.piece.lift
  (s : Slice (Array Std.I32 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i := Slice.len s
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len s
  fixed_set.piece.lift_loop { start := 0#usize, «end» := i1 } s out

/-- [rime_earned::fixed_set::piece::image]: loop body 0:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.piece.image_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
    (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v1 l
    let i1 ← i + l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i1
    let a2 ← mldsa.ring.add_assign a a1
    let v2 := index_mut_back a2
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v2 l
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i2 ← 736#usize * l
    let s1 ← mldsa.encode.pack a3 23#u32 s i2
    let v3 := deref_mut_back s1
    ok (cont (iter1, v2, v3))

/-- [rime_earned::fixed_set::piece::image]: loop 0:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.piece.image_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v2, out1) => fixed_set.piece.image_loop.body i v iter1 v2
      out1)
    (iter, v1, out)

/-- [rime_earned::fixed_set::piece::image]:
    Source: 'rime-earned/src/fixed_set/piece.rs' -/
def _root_.rime_earned.fixed_set.piece.image
  (a : mldsa.ring.Matrix) (x : Slice (Array Std.I32 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len x
  let w ← fixed_set.piece.key_part x 0#usize i
  let s := alloc.vec.Vec.deref w
  let s1 ← fixed_set.piece.lift s
  let a1 := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 a.k
  let t ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 ← 736#usize * a.k
  let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.U32 256#usize)) s1 { «end» := a.l }
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
  let s4 ← mldsa.ring.Matrix.times a s2 s3
  let v2 := deref_mut_back s4
  fixed_set.piece.image_loop { start := 0#usize, «end» := a.k } a.l s1 v2 out

end rime_earned
