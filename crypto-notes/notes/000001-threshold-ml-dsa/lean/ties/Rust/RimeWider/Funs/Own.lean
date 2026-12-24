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

/-- [rime_wider::own::trials]:
    Source: 'rime-wider/src/own.rs' -/
def _root_.rime_wider.own.trials (z : Std.U64) : Result (Array Std.U64 64#usize) := do
  rime.parts.trials z

/-- [rime_wider::own::in_range]: loop body 1:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop_body]
def _root_.rime_wider.own.in_range_loop0_loop0.body
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (inside : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inside)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) r l
    let i ← Array.index_usize a j
    let i1 ← 1#i64 <<< 29#i32
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) r l
    let i2 ← Array.index_usize a1 j
    let i3 ← 1#i64 <<< 29#i32
    let i4 ← -. i3
    ok (cont (iter1, inside && ((i < i1) && (i2 > i4))))

/-- [rime_wider::own::in_range]: loop 1:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop]
def _root_.rime_wider.own.in_range_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (inside : Bool) (l : Std.Usize)
  :
  Result Bool
  := do
  loop
    (fun (iter1, inside1) => own.in_range_loop0_loop0.body r l iter1 inside1)
    (iter, inside)

/-- [rime_wider::own::in_range]: loop body 0:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop_body]
def _root_.rime_wider.own.in_range_loop0.body
  (r : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (inside : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inside)
  | some l =>
    let inside1 ←
      own.in_range_loop0_loop0 { start := 0#usize, «end» := 256#usize } r
        inside l
    ok (cont (iter1, inside1))

/-- [rime_wider::own::in_range]: loop 0:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop]
def _root_.rime_wider.own.in_range_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (inside : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, inside1) => own.in_range_loop0.body r iter1 inside1)
    (iter, inside)

/-- [rime_wider::own::in_range]:
    Source: 'rime-wider/src/own.rs' -/
def _root_.rime_wider.own.in_range
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) : Result Bool := do
  let i ← params.L + params.K
  own.in_range_loop0 { start := 0#usize, «end» := i } r true

/-- [rime_wider::own::SET]
    Source: 'rime-wider/src/own.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.own.SET : Std.U8 := 65#u8

/-- [rime_wider::own::vector]: loop body 0:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop_body]
def _root_.rime_wider.own.vector_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (one : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done one)
  | some l =>
    let a ← Slice.index_usize x l
    let s ← Slice.update one l a
    ok (cont (iter1, s))

/-- [rime_wider::own::vector]: loop 0:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop]
def _root_.rime_wider.own.vector_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (one : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, one1) => own.vector_loop0.body x iter1 one1)
    (iter, one)

/-- [rime_wider::own::vector]: loop body 1:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop_body]
def _root_.rime_wider.own.vector_loop1.body
  (x : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (two : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done two)
  | some l =>
    let i ← params.L + l
    let a ← Slice.index_usize x i
    let s ← Slice.update two l a
    ok (cont (iter1, s))

/-- [rime_wider::own::vector]: loop 1:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop]
def _root_.rime_wider.own.vector_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (two : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, two1) => own.vector_loop1.body x iter1 two1)
    (iter, two)

/-- [rime_wider::own::vector]:
    Source: 'rime-wider/src/own.rs' -/
def _root_.rime_wider.own.vector
  (x : Slice (Array Std.I32 256#usize)) : Result rime.parts.Vector := do
  let out ← rime.parts.Vector.zero own.SET
  let ((one, two), parts_back) ← rime.parts.Vector.parts out
  let one1 ← own.vector_loop0 { start := 0#usize, «end» := params.L } x one
  let two1 ← own.vector_loop1 { start := 0#usize, «end» := params.K } x two
  ok (parts_back (one1, two1))

/-- [rime_wider::own::scaled]: loop body 1:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop_body]
def _root_.rime_wider.own.scaled_loop0_loop0.body
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (small : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) r l
    let i ← Array.index_usize a j
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) small l
    let i1 ← lift (IScalar.cast .I32 i)
    let a2 ← Array.update a1 j i1
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_wider::own::scaled]: loop 1:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop]
def _root_.rime_wider.own.scaled_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec (Array Std.I64 256#usize))
  (small : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (l : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, small1) => own.scaled_loop0_loop0.body r l iter1 small1)
    (iter, small)

/-- [rime_wider::own::scaled]: loop body 0:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop_body]
def _root_.rime_wider.own.scaled_loop0.body
  (r : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (small : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small)
  | some l =>
    let small1 ←
      own.scaled_loop0_loop0 { start := 0#usize, «end» := 256#usize } r small l
    ok (cont (iter1, small1))

/-- [rime_wider::own::scaled]: loop 0:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop]
def _root_.rime_wider.own.scaled_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec (Array Std.I64 256#usize))
  (small : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, small1) => own.scaled_loop0.body r iter1 small1)
    (iter, small)

/-- [rime_wider::own::scaled]:
    Source: 'rime-wider/src/own.rs' -/
def _root_.rime_wider.own.scaled
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result rime.parts.Vector
  := do
  let a := Array.repeat 256#usize 0#i32
  let i ← params.L + params.K
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let small ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 ← params.L + params.K
  let small1 ← own.scaled_loop0 { start := 0#usize, «end» := i1 } r small
  let s := alloc.vec.Vec.deref small1
  let v1 ← own.vector s
  rime.parts.scaled own.SET v1

/-- [rime_wider::own::key_check]:
    Source: 'rime-wider/src/own.rs' -/
def _root_.rime_wider.own.key_check
  (nb : Std.U32) (nom : Std.U64) (tilt : Std.I64) (off : Std.I64)
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result Bool
  := do
  let inside ← own.in_range r
  let b ← ct.open core.core.marker.CopyBool inside
  let b1 : Bool ←
    if b
    then do
         let v ← own.scaled r
         rime.parts.key_check own.SET nb nom tilt off v
    else ok false
  ct.open core.core.marker.CopyBool b1

/-- [rime_wider::own::accept]: loop body 0:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop_body]
def _root_.rime_wider.own.accept_loop0.body
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (challenge : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done challenge)
  | some j =>
    let i ← Array.index_usize c j
    let i1 ← mldsa.ring.centre i
    let a ← Array.update challenge j i1
    ok (cont (iter1, a))

/-- [rime_wider::own::accept]: loop 0:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop]
def _root_.rime_wider.own.accept_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (challenge : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, challenge1) => own.accept_loop0.body c iter1 challenge1)
    (iter, challenge)

/-- [rime_wider::own::accept]: loop body 1:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop_body]
def _root_.rime_wider.own.accept_loop1.body
  (coin : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some m =>
    let b := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let i ← 8#usize * m
    let i1 ← 8#usize * m
    let i2 ← i1 + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) coin { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let b1 := to_slice_mut_back s2
    let i3 ← lift (core.num.U64.from_le_bytes b1)
    let a ← Array.update words m i3
    ok (cont (iter1, a))

/-- [rime_wider::own::accept]: loop 1:
    Source: 'rime-wider/src/own.rs' -/
@[rust_loop]
def _root_.rime_wider.own.accept_loop1
  (iter : core.ops.range.Range Std.Usize) (coin : Slice Std.U8)
  (words : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, words1) => own.accept_loop1.body coin iter1 words1)
    (iter, words)

/-- [rime_wider::own::accept]:
    Source: 'rime-wider/src/own.rs' -/
def _root_.rime_wider.own.accept
  (den : Std.U64) (ln_mz : Std.U64) (trials : Array Std.U64 64#usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) (c : Array Std.U32 256#usize)
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (coin : Slice Std.U8) :
  Result Std.U8
  := do
  let challenge := Array.repeat 256#usize 0#i32
  let challenge1 ←
    own.accept_loop0 { start := 0#usize, «end» := 256#usize } c challenge
  let v ← own.scaled r
  let w ← rime.parts.times own.SET challenge1 v
  let s := alloc.vec.Vec.deref y
  let v1 ← own.vector s
  let i ← rime.parts.energy w
  let e ← rime.parts.exponent den ln_mz v1 w i
  let words := Array.repeat 64#usize 0#u64
  let words1 ←
    own.accept_loop1 { start := 0#usize, «end» := 64#usize } coin words
  let b ← rime.parts.accept trials e words1
  let i1 ← lift (core.convert.num.FromU8Bool.from b)
  ct.open core.marker.CopyU8 i1

end rime_wider
