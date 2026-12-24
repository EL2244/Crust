-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineKeys.Types
import Rust.LargeEngineKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::macs::JOIN]
    Source: 'large-engine/src/macs.rs' -/
@[global_simps, irreducible] def _root_.large_engine.macs.JOIN : Std.U8 := 0#u8

/-- [large_engine::macs::FIRST]
    Source: 'large-engine/src/macs.rs' -/
@[global_simps, irreducible] def _root_.large_engine.macs.FIRST : Std.U8 := 1#u8

/-- [large_engine::macs::SECOND]
    Source: 'large-engine/src/macs.rs' -/
@[global_simps, irreducible] def _root_.large_engine.macs.SECOND : Std.U8 := 2#u8

/-- [large_engine::macs::mac]:
    Source: 'large-engine/src/macs.rs' -/
def _root_.large_engine.macs.mac
  (keys1 : keys.Keys) (kind : Std.U8) (view : Array Std.U8 64#usize)
  (ends : (Std.Usize × Std.Usize)) (without : Std.U64) :
  Result (Array Std.U8 32#usize)
  := do
  let (i, i1) := ends
  let i2 ← i + i1
  let i3 ← i2 - keys1.me
  let pair ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) keys1.pairs i3
  let i4 ← rule.ECHO_ENDS
  let b ← rule.off without i4
  let named ← lift (UScalar.cast_fromBool .U8 (¬ b))
  let ends1 ← points.Terms.ends keys1.terms i i1
  let i5 ← Array.index_usize ends1 0#usize
  let i6 ← named * i5
  let i7 ← Array.index_usize ends1 1#usize
  let i8 ← named * i7
  let s ← lift (Array.to_slice (Array.make 3#usize [ kind, i6, i8 ]))
  let s1 ← lift (Array.to_slice view)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.short pair (Rust.toStr "large-engine/mac") s2

/-- [large_engine::macs::put_macs]: loop body 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.put_macs_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (i4 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (kind : Std.U8)
  (view : Array Std.U8 64#usize) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != i4
    then
      let a3 ←
        macs.mac
          {
            terms := { n := i, f := i1, slots := i2, base := i3, numbers := a },
            me := i4,
            «name» := a1,
            holders := a2,
            pairs := v,
            groups := v1
          } kind view (i4, l) without
      let s ← lift (Array.to_slice a3)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::macs::put_macs]: loop 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.put_macs_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (i4 : Std.Usize) (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (kind : Std.U8)
  (view : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8)
  (without : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => macs.put_macs_loop.body i i1 i2 i3 a i4 a1 a2 v v1
      kind view without iter1 out1)
    (iter, out)

/-- [large_engine::macs::put_macs]:
    Source: 'large-engine/src/macs.rs' -/
def _root_.large_engine.macs.put_macs
  (keys1 : keys.Keys) (kind : Std.U8) (view : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) (without : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let «at» := alloc.vec.Vec.len out
  let i ← 32#usize * keys1.terms.n
  let out1 ← alloc.vec.Vec.reserve Global out i
  let out2 ←
    macs.put_macs_loop { start := 0#usize, «end» := keys1.terms.n }
      keys1.terms.n keys1.terms.f keys1.terms.slots keys1.terms.base
      keys1.terms.numbers keys1.me keys1.name keys1.holders keys1.pairs
      keys1.groups kind view out1 without
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      out2 { start := «at» }
  ct.open_slice core.marker.CopyU8 s
  ok out2

/-- [large_engine::macs::holds]: loop body 1:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.holds_loop0_loop0.body
  (one : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done want)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) one
    let i1 ← Array.index_usize a i
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) want
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (i2 ^^^ i1)
    let a2 ← Array.update a1 i i3
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [large_engine::macs::holds]: loop 1:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.holds_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize))
  (one : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, want1) => macs.holds_loop0_loop0.body one iter1 want1)
    (iter, want)

/-- [large_engine::macs::holds]: loop body 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.holds_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (i4 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (kind : Std.U8)
  (view : Array Std.U8 64#usize) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done want)
  | some l =>
    if l != i4
    then
      let a3 ←
        macs.mac
          {
            terms := { n := i, f := i1, slots := i2, base := i3, numbers := a },
            me := i4,
            «name» := a1,
            holders := a2,
            pairs := v,
            groups := v1
          } kind view (l, i4) without
      let one ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a3
      let want1 ←
        macs.holds_loop0_loop0 { start := 0#usize, «end» := 32#usize } want one
      ok (cont (iter1, want1))
    else ok (cont (iter1, want))

/-- [large_engine::macs::holds]: loop 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.holds_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (i4 : Std.Usize) (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (kind : Std.U8)
  (view : Array Std.U8 64#usize) (without : Std.U64)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, want1) => macs.holds_loop0.body i i1 i2 i3 a i4 a1 a2 v v1
      kind view without iter1 want1)
    (iter, want)

/-- [large_engine::macs::holds]:
    Source: 'large-engine/src/macs.rs' -/
def _root_.large_engine.macs.holds
  (keys1 : keys.Keys) (kind : Std.U8) (view : Array Std.U8 64#usize)
  (sum : Slice Std.U8) (without : Std.U64) :
  Result Bool
  := do
  let a := Array.repeat 32#usize 0#u8
  let want ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let want1 ←
    macs.holds_loop0 { start := 0#usize, «end» := keys1.terms.n } keys1.terms.n
      keys1.terms.f keys1.terms.slots keys1.terms.base keys1.terms.numbers
      keys1.me keys1.name keys1.holders keys1.pairs keys1.groups kind view
      without want
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) want1
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  seed_engine.hash.same s sum

/-- [large_engine::macs::sums]: loop body 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.sums_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (short : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done short)
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    let i1 ← n - 1#usize
    let i2 ← 32#usize * i1
    ok (cont (iter1, short || (i < i2)))

/-- [large_engine::macs::sums]: loop 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.sums_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize) (short : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, short1) => macs.sums_loop0.body messages n iter1 short1)
    (iter, short)

/-- [large_engine::macs::sums]: loop body 3:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.sums_loop1_loop0_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize messages j
    let i1 ← 32#usize * l
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i2
    let i4 ← lift (UScalar.cast_fromBool .Usize (l >= j))
    let i5 ← l + i4
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out i5
    let (i6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        i
    let i7 ← lift (i6 ^^^ i3)
    let v2 := index_mut_back1 i7
    let out1 := index_mut_back v2
    ok (cont (iter1, out1))

/-- [large_engine::macs::sums]: loop 3:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.sums_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (j : Std.Usize) (l : Std.Usize)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => macs.sums_loop1_loop0_loop0.body messages j l iter1
      out1)
    (iter, out)

/-- [large_engine::macs::sums]: loop body 2:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.sums_loop1_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      macs.sums_loop1_loop0_loop0 { start := 0#usize, «end» := 32#usize }
        messages out j l
    ok (cont (iter1, out1))

/-- [large_engine::macs::sums]: loop 2:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.sums_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (j : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => macs.sums_loop1_loop0.body messages j iter1 out1)
    (iter, out)

/-- [large_engine::macs::sums]: loop body 1:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.sums_loop1.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← n - 1#usize
    let out1 ←
      macs.sums_loop1_loop0 { start := 0#usize, «end» := i } messages out j
    ok (cont (iter1, out1))

/-- [large_engine::macs::sums]: loop 1:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.sums_loop1
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => macs.sums_loop1.body messages n iter1 out1)
    (iter, out)

/-- [large_engine::macs::sums]:
    Source: 'large-engine/src/macs.rs' -/
def _root_.large_engine.macs.sums
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let n := Slice.len messages
  let short ← macs.sums_loop0 { start := 0#usize, «end» := n } messages n false
  if short
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 32#usize
    let out ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v n
    let out1 ← macs.sums_loop1 { start := 0#usize, «end» := n } messages n out
    ok (core.result.Result.Ok out1)

/-- [large_engine::macs::pads]: loop body 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.pads_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (i4 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (round : Std.Usize)
  (view : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Stream)) (alloc.vec.Vec mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i4 l
    let i6 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i4 l
    let ends ←
      points.Terms.ends
        { n := i, f := i1, slots := i2, base := i3, numbers := a } i5 i6
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v l
    let i7 ← lift (UScalar.cast .U16 round)
    let a2 ← lift (core.num.U16.to_le_bytes i7)
    let s ← lift (Array.to_slice a2)
    let s1 ← lift (Array.to_slice view)
    let s2 ← lift (Array.to_slice ends)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let s4 ← seed_engine.hash.prf a1 (Rust.toStr "large-engine/pad") s3
    let out1 ← alloc.vec.Vec.push out s4
    ok (cont (iter1, out1))

/-- [large_engine::macs::pads]: loop 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.pads_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (i4 : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (round : Std.Usize) (view : Array Std.U8 64#usize)
  (out : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (alloc.vec.Vec mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, out1) => macs.pads_loop.body i i1 i2 i3 a i4 v round view
      iter1 out1)
    (iter, out)

/-- [large_engine::macs::pads]:
    Source: 'large-engine/src/macs.rs' -/
def _root_.large_engine.macs.pads
  (keys1 : keys.Keys) (round : Std.Usize) (view : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec mldsa.keccak.Stream)
  := do
  let out := alloc.vec.Vec.with_capacity mldsa.keccak.Stream keys1.terms.n
  macs.pads_loop { start := 0#usize, «end» := keys1.terms.n } keys1.terms.n
    keys1.terms.f keys1.terms.slots keys1.terms.base keys1.terms.numbers
    keys1.me keys1.pairs round view out

/-- [large_engine::macs::add_pads]: loop body 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.add_pads_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (me : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pads : Slice mldsa.keccak.Stream)
  (one : base.Planes B Clause0_Word) (up : base.Planes B Clause0_Word)
  (down : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    mldsa.keccak.Stream) × (base.Planes B Clause0_Word) × (base.Planes B
    Clause0_Word) × (base.Planes B Clause0_Word)) ((Slice mldsa.keccak.Stream)
    × (base.Planes B Clause0_Word) × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, up, down))
  | some l =>
    if l != me
    then
      let (s, index_mut_back) ← Slice.index_mut_usize pads l
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut one.data)
      let i2 ← i * i1
      let r ← baseBaseInst.RING
      let i3 ← base.Ring.bits r
      let (s2, s3) ← baseBaseInst.draw s s1 i2 i3
      if l > me
      then
        let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut up.data)
        let v := deref_mut_back s3
        let s5 := alloc.vec.Vec.deref v
        let s6 ← baseBaseInst.add_lanes s4 0#usize s5 0#usize one.count
        let v1 := deref_mut_back1 s6
        let s7 := index_mut_back s2
        ok (cont (iter1, s7, { one with data := v }, { up with data := v1 },
          down))
      else
        let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut down.data)
        let v := deref_mut_back s3
        let s5 := alloc.vec.Vec.deref v
        let s6 ← baseBaseInst.add_lanes s4 0#usize s5 0#usize one.count
        let v1 := deref_mut_back1 s6
        let s7 := index_mut_back s2
        ok (cont (iter1, s7, { one with data := v }, up,
          { down with data := v1 }))
    else ok (cont (iter1, pads, one, up, down))

/-- [large_engine::macs::add_pads]: loop 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.add_pads_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (pads : Slice mldsa.keccak.Stream) (i : Std.Usize) (i1 : Std.Usize)
  (one : base.Planes B Clause0_Word) (up : base.Planes B Clause0_Word)
  (down : base.Planes B Clause0_Word) :
  Result ((Slice mldsa.keccak.Stream) × (base.Planes B Clause0_Word) ×
    (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, pads1, one1, up1, down1) => macs.add_pads_loop0.body
      baseBaseInst me i i1 iter1 pads1 one1 up1 down1)
    (iter, pads, one, up, down)

/-- [large_engine::macs::add_pads]: loop body 1:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.add_pads_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (up : base.Planes B Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (x : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some c =>
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst x c
    let s1 := alloc.vec.Vec.deref up.data
    let i ← c * x.count
    let s2 ← baseBaseInst.add_lanes s 0#usize s1 i x.count
    let x1 := plane_mut_back s2
    ok (cont (iter1, x1))

/-- [large_engine::macs::add_pads]: loop 1:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.add_pads_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes B Clause0_Word)
  (up : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, x1) => macs.add_pads_loop1.body baseBaseInst up iter1 x1)
    (iter, x)

/-- [large_engine::macs::add_pads]:
    Source: 'large-engine/src/macs.rs' -/
def _root_.large_engine.macs.add_pads
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (me : Std.Usize) (pads : Slice mldsa.keccak.Stream)
  (x : base.Planes B Clause0_Word) :
  Result ((Slice mldsa.keccak.Stream) × (base.Planes B Clause0_Word))
  := do
  let i ← x.planes * x.count
  let one ← base.Planes.new baseBaseInst 1#usize i
  let up ←
    base.Planes.Insts.CoreCloneClone.clone
      baseBaseInst.coremarkerCopyInst.cloneInst baseBaseInst
      baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst one
  let down ←
    base.Planes.Insts.CoreCloneClone.clone
      baseBaseInst.coremarkerCopyInst.cloneInst baseBaseInst
      baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst one
  let i1 := Slice.len pads
  let (pads1, up1, down1) ←
    macs.add_pads_loop0 baseBaseInst { start := 0#usize, «end» := i1 } me pads
      x.planes x.count one up down
  let i2 ← baseBaseInst.neg 1#u64
  let up2 ← base.Planes.add_scaled baseBaseInst up1 down1 i2
  let x1 ←
    macs.add_pads_loop1 baseBaseInst { start := 0#usize, «end» := x.planes } x
      up2
  ok (pads1, x1)

/-- [large_engine::macs::put]: loop body 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop_body]
def _root_.large_engine.macs.put_loop.body
  (x : Slice base.Data) (iter : core.ops.range.Range Std.Usize)
  (text1 : text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text) text.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done text1)
  | some i =>
    let d ← Slice.index_usize x i
    match d with
    | base.Data.None => ok (cont (iter1, text1))
    | base.Data.Bit x1 =>
      let text2 ←
        text.Text.put_all base.Bit.Insts.Large_engineBaseBaseU64 text1 x1
          1#usize
      ok (cont (iter1, text2))
    | base.Data.Small x1 =>
      let text2 ←
        text.Text.put_all base.Small.Insts.Large_engineBaseBaseU32 text1 x1
          17#usize
      ok (cont (iter1, text2))
    | base.Data.Wide x1 =>
      let text2 ←
        text.Text.put_all base.Wide.Insts.Large_engineBaseBaseU64 text1 x1
          64#usize
      ok (cont (iter1, text2))
    | base.Data.Q x1 =>
      let text2 ←
        text.Text.put_all base.Q.Insts.Large_engineBaseBaseU32 text1 x1
          23#usize
      ok (cont (iter1, text2))
    | base.Data.Huge x1 =>
      let text2 ←
        text.Text.put_all base.Huge.Insts.Large_engineBaseBaseU128 text1 x1
          104#usize
      ok (cont (iter1, text2))

/-- [large_engine::macs::put]: loop 0:
    Source: 'large-engine/src/macs.rs' -/
@[rust_loop]
def _root_.large_engine.macs.put_loop
  (iter : core.ops.range.Range Std.Usize) (text1 : text.Text)
  (x : Slice base.Data) :
  Result text.Text
  := do
  loop
    (fun (iter1, text2) => macs.put_loop.body x iter1 text2)
    (iter, text1)

/-- [large_engine::macs::put]:
    Source: 'large-engine/src/macs.rs' -/
def _root_.large_engine.macs.put (text1 : text.Text) (x : Slice base.Data) : Result text.Text := do
  let i := Slice.len x
  macs.put_loop { start := 0#usize, «end» := i } text1 x

/-- [large_engine::macs::chain]:
    Source: 'large-engine/src/macs.rs' -/
def _root_.large_engine.macs.chain
  (round : Std.Usize) (before : Array Std.U8 64#usize)
  («public» : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← lift (UScalar.cast .U16 round)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice before)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, «public» ]))
  seed_engine.hash.digest (Rust.toStr "large-engine/chain") s2

/-- [large_engine::macs::list_name]:
    Source: 'large-engine/src/macs.rs' -/
def _root_.large_engine.macs.list_name
  (which : Std.U8) (view : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ which ]))
  let s1 ← lift (Array.to_slice view)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "large-engine/list-name") s2

end large_engine
