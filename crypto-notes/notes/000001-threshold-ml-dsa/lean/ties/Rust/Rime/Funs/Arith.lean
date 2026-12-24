-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::arith::dot]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.dot_loop.body
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← Array.index_usize b i
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let s1 ← lift (core.num.I64.wrapping_add s i5)
    ok (cont (iter1, s1))

/-- [rime::arith::dot]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 256#usize)
  (b : Array Std.I32 256#usize) (s : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => arith.dot_loop.body a b iter1 s1)
    (iter, s)

/-- [rime::arith::dot]:
    Source: 'rime/src/arith.rs' -/
@[reducible]
def _root_.rime.arith.dot
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize) :
  Result Std.I64
  := do
  arith.dot_loop { start := 0#usize, «end» := 256#usize } a b 0#i64

/-- [rime::arith::dots]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.dots_loop.body
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let a1 ← Slice.index_usize a l
    let a2 ← Slice.index_usize b l
    let i ← arith.dot a1 a2
    let s1 ← s + i
    ok (cont (iter1, s1))

/-- [rime::arith::dots]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.dots_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (b : Slice (Array Std.I32 256#usize)) (s : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => arith.dots_loop.body a b iter1 s1)
    (iter, s)

/-- [rime::arith::dots]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.dots
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize)) :
  Result Std.I64
  := do
  let i := Slice.len a
  arith.dots_loop { start := 0#usize, «end» := i } a b 0#i64

/-- [rime::arith::{impl zeroize::Zeroize for rime::arith::Pair}::zeroize]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.Pair.Insts.ZeroizeZeroize.zeroize
  (self : arith.Pair) : Result arith.Pair := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))
      self.one
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))
      self.two
  ok { one := v, two := v1 }

/-- Trait implementation: [rime::arith::{impl zeroize::Zeroize for rime::arith::Pair}]
    Source: 'rime/src/arith.rs' -/
@[reducible]
def _root_.rime.arith.Pair.Insts.ZeroizeZeroize : zeroize.Zeroize arith.Pair := {
  zeroize := arith.Pair.Insts.ZeroizeZeroize.zeroize
}

/-- [rime::arith::zeros]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.zeros
  (count : Std.Usize) : Result (alloc.vec.Vec (Array Std.I32 256#usize)) := do
  let a := Array.repeat 256#usize 0#i32
  alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
    count

/-- [rime::arith::zero]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.zero (level : params.Level) : Result (wipe.Wiped arith.Pair) := do
  let v ← arith.zeros level.l
  let v1 ← arith.zeros level.k
  wipe.Wiped.new arith.Pair.Insts.ZeroizeZeroize { one := v, two := v1 }

/-- [rime::arith::positive]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.positive (x : Std.I64) : Result Std.I64 := do
  let i ← x >>> 63#i32
  let i1 ← core.hint.black_box i
  let i2 ← lift (~~~ i1)
  ok (x &&& i2)

/-- [rime::arith::below]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.below (x : Std.I64) (y : Std.I64) : Result Std.I64 := do
  let i ← lift (~~~ y)
  let i1 ← lift (x &&& i)
  let i2 ← lift (x ^^^ y)
  let i3 ← lift (~~~ i2)
  let i4 ← lift (core.num.I64.wrapping_sub x y)
  let i5 ← lift (i3 &&& i4)
  let i6 ← lift (i1 ||| i5)
  i6 >>> 63#i32

/-- [rime::arith::pick]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.pick (m : Std.I64) (a : Std.I64) (b : Std.I64) : Result Std.I64 := do
  let i ← core.hint.black_box m
  let i1 ← lift (a ^^^ b)
  let i2 ← lift (i &&& i1)
  ok (b ^^^ i2)

/-- [rime::arith::magnitude]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.magnitude (x : Std.I64) : Result Std.I64 := do
  let i ← x >>> 63#i32
  let s ← core.hint.black_box i
  let i1 ← lift (x ^^^ s)
  ok (core.num.I64.wrapping_sub i1 s)

/-- [rime::arith::clamp]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.clamp
  (x : Std.I64) (lo : Std.I64) (hi : Std.I64) : Result Std.I64 := do
  let i ← arith.below hi x
  let x1 ← arith.pick i hi x
  let i1 ← arith.below x1 lo
  arith.pick i1 lo x1

/-- [rime::arith::least]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.least (x : Std.I64) (y : Std.I64) : Result Std.I64 := do
  let i ← arith.below y x
  arith.pick i y x

/-- [rime::arith::isqrt]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.isqrt_loop.body
  (iter : core.ops.range.Range Std.U32) (r : Std.U64) (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U64 × Std.U64)
    Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done r)
  | some step =>
    let i ← 2#u32 * step
    let i1 ← 62#u32 - i
    let bit ← 1#u64 <<< i1
    let t ← r + bit
    let i2 ← lift (core.num.U64.wrapping_sub x t)
    let i3 ← i2 >>> 63#i32
    let i4 ← lift (i3 ^^^ 1#u64)
    let i5 ← lift (core.num.U64.wrapping_sub 0#u64 i4)
    let take ← core.hint.black_box i5
    let i6 ← lift (t &&& take)
    let x1 ← x - i6
    let i7 ← r >>> 1#i32
    let i8 ← lift (bit &&& take)
    let r1 ← i7 + i8
    ok (cont (iter1, r1, x1))

/-- [rime::arith::isqrt]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.isqrt_loop
  (iter : core.ops.range.Range Std.U32) (r : Std.U64) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, r1, x1) => arith.isqrt_loop.body iter1 r1 x1)
    (iter, r, x)

/-- [rime::arith::isqrt]:
    Source: 'rime/src/arith.rs' -/
@[reducible]
def _root_.rime.arith.isqrt (x : Std.U64) : Result Std.U64 := do
  arith.isqrt_loop { start := 0#u32, «end» := 32#u32 } 0#u64 x

/-- [rime::arith::freeze64]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.freeze64 (a : Std.I64) : Result Std.I32 := do
  let i ← mldsa.ring.reduce_signed a
  ok (UScalar.hcast .I32 i)

/-- [rime::arith::conj]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.conj_loop.body
  (p : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← 256#usize - i
    let i2 ← Array.index_usize p i1
    let i3 ← -. i2
    let a ← Array.update o i i3
    ok (cont (iter1, a))

/-- [rime::arith::conj]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.conj_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (o : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, o1) => arith.conj_loop.body p iter1 o1)
    (iter, o)

/-- [rime::arith::conj]:
    Source: 'rime/src/arith.rs' -/
@[reducible]
def _root_.rime.arith.conj
  (p : Array Std.I32 256#usize) : Result (Array Std.I32 256#usize) := do
  arith.conj_loop { start := 1#usize, «end» := 256#usize } p p

/-- [rime::arith::start]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.start (e : Std.Usize) : Result Std.Usize := do
  if e < 256#usize
  then 256#usize - e
  else 768#usize - e

/-- [rime::arith::turns]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.turns_loop.body
  (c : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U16 256#usize) (i : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    256#usize) × Std.Usize) ((Array Std.U16 256#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, i))
  | some j =>
    let i1 ← Array.index_usize c j
    let j1 ← if i1 < 0#i32
             then j + 256#usize
             else ok j
    let i2 ← arith.start j1
    let i3 ← lift (UScalar.cast .U16 i2)
    let a1 ← Array.update a i i3
    let i4 ← Array.index_usize c j
    let i5 ← lift (core.convert.num.FromUsizeBool.from (i4 != 0#i32))
    let i6 ← i + i5
    ok (cont (iter1, a1, i6))

/-- [rime::arith::turns]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.turns_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I32 256#usize)
  (a : Array Std.U16 256#usize) (i : Std.Usize) :
  Result ((Array Std.U16 256#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, a1, i1) => arith.turns_loop.body c iter1 a1 i1)
    (iter, a, i)

/-- [rime::arith::turns]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.turns (c : Array Std.I32 256#usize) : Result arith.Turns := do
  let a := Array.repeat 256#usize 0#u16
  let (a1, i) ←
    arith.turns_loop { start := 0#usize, «end» := 256#usize } c a 0#usize
  ok { starts := a1, count := i }

/-- [rime::arith::add_turned]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.add_turned_loop.body
  (turned : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.I32 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    32#usize)) (Array Std.I32 32#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize o i
    let i2 ← Slice.index_usize turned i
    let i3 ← lift (core.num.I32.wrapping_add i1 i2)
    let a ← Array.update o i i3
    ok (cont (iter1, a))

/-- [rime::arith::add_turned]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.add_turned_loop
  (iter : core.ops.range.Range Std.Usize) (turned : Slice Std.I32)
  (o : Array Std.I32 32#usize) :
  Result (Array Std.I32 32#usize)
  := do
  loop
    (fun (iter1, o1) => arith.add_turned_loop.body turned iter1 o1)
    (iter, o)

/-- [rime::arith::add_turned]:
    Source: 'rime/src/arith.rs' -/
@[reducible]
def _root_.rime.arith.add_turned
  (turned : Slice Std.I32) (o : Array Std.I32 32#usize) :
  Result (Array Std.I32 32#usize)
  := do
  arith.add_turned_loop { start := 0#usize, «end» := 32#usize } turned o

/-- [rime::arith::mul_part]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.mul_part_loop.body
  (a : Array Std.U16 256#usize) (ext1 : Array Std.I32 768#usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.I32 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    32#usize)) (Array Std.I32 32#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some m =>
    let i ← Array.index_usize a m
    let i1 ← lift (UScalar.cast .Usize i)
    let «from» ← i1 + «at»
    let i2 ← «from» + 32#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I32)) ext1
        { start := «from», «end» := i2 }
    let o2 ← arith.add_turned s o
    ok (cont (iter1, o2))

/-- [rime::arith::mul_part]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.mul_part_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U16 256#usize)
  (ext1 : Array Std.I32 768#usize) («at» : Std.Usize)
  (o : Array Std.I32 32#usize) :
  Result (Array Std.I32 32#usize)
  := do
  loop
    (fun (iter1, o1) => arith.mul_part_loop.body a ext1 «at» iter1 o1)
    (iter, o)

/-- [rime::arith::mul_part]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.mul_part
  (c : arith.Turns) (ext1 : Array Std.I32 768#usize) («at» : Std.Usize)
  (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  let o := Array.repeat 32#usize 0#i32
  let o1 ←
    arith.mul_part_loop { start := 0#usize, «end» := c.count } c.starts ext1
      «at» o
  let i ← «at» + 32#usize
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.I32)) out
      { start := «at», «end» := i }
  let s1 ← lift (Array.to_slice o1)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI32 s s1
  ok (index_mut_back s2)

/-- [rime::arith::mul_turns]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.mul_turns_loop0.body
  (p : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (ext1 : Array Std.I32 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    768#usize)) (Array Std.I32 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ext1)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← core.num.I32.wrapping_neg i1
    let ext2 ← Array.update ext1 i i2
    let i3 ← Array.index_usize p i
    let i4 ← 256#usize + i
    let ext3 ← Array.update ext2 i4 i3
    let i5 ← Array.index_usize p i
    let i6 ← core.num.I32.wrapping_neg i5
    let i7 ← 512#usize + i
    let a ← Array.update ext3 i7 i6
    ok (cont (iter1, a))

/-- [rime::arith::mul_turns]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.mul_turns_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (ext1 : Array Std.I32 768#usize) :
  Result (Array Std.I32 768#usize)
  := do
  loop
    (fun (iter1, ext2) => arith.mul_turns_loop0.body p iter1 ext2)
    (iter, ext1)

/-- [rime::arith::mul_turns]: loop body 1:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.mul_turns_loop1.body
  (c : arith.Turns) (ext1 : Array Std.I32 768#usize)
  (iter : core.ops.range.Range Std.Usize) (o : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some m =>
    let i ← 32#usize * m
    let o2 ← arith.mul_part c ext1 i o
    ok (cont (iter1, o2))

/-- [rime::arith::mul_turns]: loop 1:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.mul_turns_loop1
  (iter : core.ops.range.Range Std.Usize) (c : arith.Turns)
  (ext1 : Array Std.I32 768#usize) (o : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, o1) => arith.mul_turns_loop1.body c ext1 iter1 o1)
    (iter, o)

/-- [rime::arith::mul_turns]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.mul_turns
  (c : arith.Turns) (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  let ext1 := Array.repeat 768#usize 0#i32
  let ext2 ←
    arith.mul_turns_loop0 { start := 0#usize, «end» := 256#usize } p ext1
  let o := Array.repeat 256#usize 0#i32
  let o1 ←
    arith.mul_turns_loop1 { start := 0#usize, «end» := 8#usize } c ext2 o
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) ext2
  ok o1

/-- [rime::arith::mul_sparse]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.mul_sparse
  (c : Array Std.I32 256#usize) (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  let t ← arith.turns c
  arith.mul_turns t p

/-- [rime::arith::scale]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.scale_loop.body
  (v : Slice (Array Std.I32 256#usize)) (terms : arith.Turns)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize v l
    let a1 ← arith.mul_turns terms a
    let s ← Slice.update out l a1
    ok (cont (iter1, s))

/-- [rime::arith::scale]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.scale_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (out : Slice (Array Std.I32 256#usize)) (terms : arith.Turns) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, out1) => arith.scale_loop.body v terms iter1 out1)
    (iter, out)

/-- [rime::arith::scale]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.scale
  (c : Array Std.I32 256#usize) (v : Slice (Array Std.I32 256#usize))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let terms ← arith.turns c
  let i := Slice.len v
  arith.scale_loop { start := 0#usize, «end» := i } v out terms

/-- [rime::arith::times]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.times
  (level : params.Level) (c : Array Std.I32 256#usize) (share1 : arith.Pair) :
  Result (wipe.Wiped arith.Pair)
  := do
  let w ← arith.zero level
  let s := alloc.vec.Vec.deref share1.one
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w.one)
  let s2 ← arith.scale c s s1
  let s3 := alloc.vec.Vec.deref share1.two
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut w.two)
  let s5 ← arith.scale c s3 s4
  let v := deref_mut_back s2
  let v1 := deref_mut_back1 s5
  ok { one := v, two := v1 }

/-- [rime::arith::add_poly]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.add_poly_loop.body
  (weight : Std.I32) (x : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← Array.index_usize acc i
    let i2 ← Array.index_usize x i
    let i3 ← lift (core.num.I32.wrapping_mul weight i2)
    let i4 ← lift (core.num.I32.wrapping_add i1 i3)
    let a ← Array.update acc i i4
    ok (cont (iter1, a))

/-- [rime::arith::add_poly]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.add_poly_loop
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I32)
  (x : Array Std.I32 256#usize) (acc : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, acc1) => arith.add_poly_loop.body weight x iter1 acc1)
    (iter, acc)

/-- [rime::arith::add_poly]:
    Source: 'rime/src/arith.rs' -/
@[reducible]
def _root_.rime.arith.add_poly
  (weight : Std.I32) (x : Array Std.I32 256#usize)
  (acc : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  arith.add_poly_loop { start := 0#usize, «end» := 256#usize } weight x acc

/-- [rime::arith::add_times]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.add_times_loop.body
  (weight : Std.I32) (x : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (acc : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some l =>
    let a ← Slice.index_usize x l
    let (a1, index_mut_back) ← Slice.index_mut_usize acc l
    let a2 ← arith.add_poly weight a a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime::arith::add_times]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.add_times_loop
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I32)
  (x : Slice (Array Std.I32 256#usize)) (acc : Slice (Array Std.I32 256#usize))
  :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, acc1) => arith.add_times_loop.body weight x iter1 acc1)
    (iter, acc)

/-- [rime::arith::add_times]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.add_times
  (weight : Std.I32) (x : Slice (Array Std.I32 256#usize))
  (acc : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len x
  arith.add_times_loop { start := 0#usize, «end» := i } weight x acc

/-- [rime::arith::add_scaled]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.add_scaled
  (weight : Std.I32) (e : arith.Pair) (acc : arith.Pair) :
  Result arith.Pair
  := do
  let s := alloc.vec.Vec.deref e.one
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut acc.one)
  let s2 ← arith.add_times weight s s1
  let i ← 4#i32 * weight
  let s3 := alloc.vec.Vec.deref e.two
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut acc.two)
  let s5 ← arith.add_times i s3 s4
  let v := deref_mut_back s2
  let v1 := deref_mut_back1 s5
  ok { one := v, two := v1 }

/-- [rime::arith::reduce_poly]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.reduce_poly_loop.body
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← fips.freeze i1
    let a ← Array.update p i i2
    ok (cont (iter1, a))

/-- [rime::arith::reduce_poly]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.reduce_poly_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, p1) => arith.reduce_poly_loop.body iter1 p1)
    (iter, p)

/-- [rime::arith::reduce_poly]:
    Source: 'rime/src/arith.rs' -/
@[reducible]
def _root_.rime.arith.reduce_poly
  (p : Array Std.I32 256#usize) : Result (Array Std.I32 256#usize) := do
  arith.reduce_poly_loop { start := 0#usize, «end» := 256#usize } p

/-- [rime::arith::add_mod]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.add_mod_loop.body
  (weight : Std.I32) (x : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (acc : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some l =>
    let a ← Slice.index_usize x l
    let (a1, index_mut_back) ← Slice.index_mut_usize acc l
    let a2 ← arith.add_poly weight a a1
    let acc1 := index_mut_back a2
    let (a3, index_mut_back1) ← Slice.index_mut_usize acc1 l
    let a4 ← arith.reduce_poly a3
    let s := index_mut_back1 a4
    ok (cont (iter1, s))

/-- [rime::arith::add_mod]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.add_mod_loop
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I32)
  (x : Slice (Array Std.I32 256#usize)) (acc : Slice (Array Std.I32 256#usize))
  :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, acc1) => arith.add_mod_loop.body weight x iter1 acc1)
    (iter, acc)

/-- [rime::arith::add_mod]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.add_mod
  (weight : Std.I32) (x : Slice (Array Std.I32 256#usize))
  (acc : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len x
  arith.add_mod_loop { start := 0#usize, «end» := i } weight x acc

/-- [rime::arith::image]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.image
  (a : mldsa.ring.Matrix) (x : arith.Pair) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let v ← arith.zeros a.k
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let s := alloc.vec.Vec.deref x.one
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s2 ← fips.mat_vec a s s1
  let s3 := alloc.vec.Vec.deref x.two
  let v1 := deref_mut_back s2
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s5 ← arith.add_mod 1#i32 s3 s4
  let v2 := deref_mut_back1 s5
  ok v2

/-- [rime::arith::respond_poly]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.respond_poly_loop.body
  (y : Array Std.I32 256#usize) (w : Array Std.I32 256#usize)
  (inverse : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize y i
    let i2 ← Array.index_usize w i
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← lift (IScalar.cast .I64 inverse)
    let i5 ← lift (core.num.I64.wrapping_mul i3 i4)
    let i6 ← arith.freeze64 i5
    let i7 ← lift (core.num.I32.wrapping_add i1 i6)
    let i8 ← fips.freeze i7
    let a ← Array.update o i i8
    ok (cont (iter1, a))

/-- [rime::arith::respond_poly]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.respond_poly_loop
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I32 256#usize)
  (w : Array Std.I32 256#usize) (inverse : Std.I32)
  (o : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, o1) => arith.respond_poly_loop.body y w inverse iter1 o1)
    (iter, o)

/-- [rime::arith::respond_poly]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.respond_poly
  (y : Array Std.I32 256#usize) (w : Array Std.I32 256#usize)
  (inverse : Std.I32) :
  Result (Array Std.I32 256#usize)
  := do
  let o := Array.repeat 256#usize 0#i32
  arith.respond_poly_loop { start := 0#usize, «end» := 256#usize } y w inverse
    o

/-- [rime::arith::respond]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.respond_loop.body
  (y : Slice (Array Std.I32 256#usize)) (w : Slice (Array Std.I32 256#usize))
  (inverse : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (z : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let a ← Slice.index_usize y l
    let a1 ← Slice.index_usize w l
    let a2 ← arith.respond_poly a a1 inverse
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) z l
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime::arith::respond]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.respond_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I32 256#usize))
  (w : Slice (Array Std.I32 256#usize)) (inverse : Std.I32)
  (z : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, z1) => arith.respond_loop.body y w inverse iter1 z1)
    (iter, z)

/-- [rime::arith::respond]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.respond
  (y : Slice (Array Std.I32 256#usize)) (w : Slice (Array Std.I32 256#usize))
  (inverse : Std.I32) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let i := Slice.len y
  let v ← arith.zeros i
  let z ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len y
  arith.respond_loop { start := 0#usize, «end» := i1 } y w inverse z

/-- [rime::arith::differ_poly]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.differ_poly_loop.body
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (d : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let d1 ← lift (d ||| i3)
    ok (cont (iter1, d1))

/-- [rime::arith::differ_poly]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.differ_poly_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 256#usize)
  (b : Array Std.I32 256#usize) (d : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, d1) => arith.differ_poly_loop.body a b iter1 d1)
    (iter, d)

/-- [rime::arith::differ_poly]:
    Source: 'rime/src/arith.rs' -/
@[reducible]
def _root_.rime.arith.differ_poly
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize) :
  Result Std.I32
  := do
  arith.differ_poly_loop { start := 0#usize, «end» := 256#usize } a b 0#i32

/-- [rime::arith::equal]: loop body 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop_body]
def _root_.rime.arith.equal_loop.body
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (d : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some l =>
    let a1 ← Slice.index_usize a l
    let a2 ← Slice.index_usize b l
    let i ← arith.differ_poly a1 a2
    let d1 ← lift (d ||| i)
    ok (cont (iter1, d1))

/-- [rime::arith::equal]: loop 0:
    Source: 'rime/src/arith.rs' -/
@[rust_loop]
def _root_.rime.arith.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (b : Slice (Array Std.I32 256#usize)) (d : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, d1) => arith.equal_loop.body a b iter1 d1)
    (iter, d)

/-- [rime::arith::equal]:
    Source: 'rime/src/arith.rs' -/
def _root_.rime.arith.equal
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize)) :
  Result Bool
  := do
  let i := Slice.len a
  let d ← arith.equal_loop { start := 0#usize, «end» := i } a b 0#i32
  let i1 ← core.hint.black_box d
  ct.open core.core.marker.CopyBool (i1 = 0#i32)

end rime
