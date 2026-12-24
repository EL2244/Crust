-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineKeys.Types
import Rust.LargeEngineKeys.Funs.CoreSrcArrayEquality
import Rust.LargeEngineKeys.Funs.Program
import Rust.LargeEngineKeys.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::groups::of]: loop body 1:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.of_loop0_loop0.body
  (me : Std.Usize) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 3#usize))) (alloc.vec.Vec (Array Std.U8 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let low ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize a me
    let high ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize b me
    if a != me
    then
      let i ← lift (UScalar.cast .U8 low)
      let i1 ← a + b
      let i2 ← i1 + me
      let i3 ← i2 - low
      let i4 ← i3 - high
      let i5 ← lift (UScalar.cast .U8 i4)
      let i6 ← lift (UScalar.cast .U8 high)
      let out1 ←
        alloc.vec.Vec.push out (Array.make 3#usize [ i, i5, i6 ] : Array Std.U8
          3#usize)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::groups::of]: loop 1:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 3#usize)) (b : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 3#usize))
  := do
  loop
    (fun (iter1, out1) => groups.of_loop0_loop0.body me b iter1 out1)
    (iter, out)

/-- [large_engine::groups::of]: loop body 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.of_loop0.body
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 3#usize))) (alloc.vec.Vec (Array Std.U8 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← if b = me
            then ok 0#usize
            else ok b
    let out1 ← groups.of_loop0_loop0 { start := 0#usize, «end» := i } me out b
    ok (cont (iter1, out1))

/-- [large_engine::groups::of]: loop 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.of_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 3#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 3#usize))
  := do
  loop
    (fun (iter1, out1) => groups.of_loop0.body me iter1 out1)
    (iter, out)

/-- [large_engine::groups::of]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.of
  (n : Std.Usize) (me : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 3#usize))
  := do
  let i ← n - 1#usize
  let i1 ← n - 2#usize
  let i2 ← i * i1
  let i3 ← i2 / 2#usize
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 3#usize) i3
  groups.of_loop0 { start := 0#usize, «end» := n } me out

/-- [large_engine::keys::{impl core::ops::drop::Drop for large_engine::keys::Keys}::drop]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.Insts.CoreOpsDropDrop.drop
  (self : keys.Keys) : Result keys.Keys := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.groups
  ok { self with pairs := v, groups := v1 }

/-- [large_engine::keys::blank]: loop body 0:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.large_engine.keys.blank_loop.body
  (x : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (acc : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← Slice.index_usize x i
    let acc1 ← lift (acc ||| i1)
    ok (cont (iter1, acc1))

/-- [large_engine::keys::blank]: loop 0:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop]
def _root_.large_engine.keys.blank_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8) (acc : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, acc1) => keys.blank_loop.body x iter1 acc1)
    (iter, acc)

/-- [large_engine::keys::blank]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.blank (x : Slice Std.U8) : Result Bool := do
  let i := Slice.len x
  let acc ← keys.blank_loop { start := 0#usize, «end» := i } x 0#u8
  ct.open core.core.marker.CopyBool (acc = 0#u8)

/-- [large_engine::keys::{impl core::clone::Clone for large_engine::keys::Keys}::clone]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.Insts.CoreCloneClone.clone
  (self : keys.Keys) : Result keys.Keys := do
  let t ← points.Terms.Insts.CoreCloneClone.clone self.terms
  let i ← lift (core.clone.impls.CloneUsize.clone self.me)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.name
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.holders
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) self.pairs
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) self.groups
  ok
    { terms := t, me := i, «name» := a, holders := a1, pairs := v, groups := v1
    }

/-- Trait implementation: [large_engine::keys::{impl core::clone::Clone for large_engine::keys::Keys}]
    Source: 'large-engine/src/keys.rs' -/
@[reducible]
def _root_.large_engine.keys.Keys.Insts.CoreCloneClone : core.clone.Clone keys.Keys := {
  clone := keys.Keys.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::keys::{impl core::ops::drop::Drop for large_engine::keys::Keys}]
    Source: 'large-engine/src/keys.rs' -/
@[reducible]
def _root_.large_engine.keys.Keys.Insts.CoreOpsDropDrop : core.ops.drop.Drop keys.Keys := {
  drop := keys.Keys.Insts.CoreOpsDropDrop.drop
}

/-- [large_engine::keys::HEAD]
    Source: 'large-engine/src/keys.rs' -/
@[global_simps, irreducible] def _root_.large_engine.keys.HEAD : Std.Usize := 132#usize

/-- [large_engine::keys::sum]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.sum
  (b : Slice Std.U8) : Result (zeroize.Zeroizing (Array Std.U8 64#usize)) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ b ]))
  let a ← seed_engine.hash.digest (Rust.toStr "large-engine/keys") s
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [large_engine::keys::{large_engine::keys::Keys}::encode]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.encode
  (self : keys.Keys) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i ← keys.HEAD + 65#usize
  let i1 ← 33#usize * self.terms.n
  let i2 ← i + i1
  let i3 := alloc.vec.Vec.len self.groups
  let i4 ← 32#usize * i3
  let i5 ← i2 + i4
  let v := alloc.vec.Vec.with_capacity Std.U8 i5
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← points.Terms.encode self.terms
  let s := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let out1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let i6 ← lift (UScalar.cast .U8 self.me)
  let v5 ← alloc.vec.Vec.push v4 i6
  let out2 := deref_mut_back1 v5
  let (v6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let s1 ← lift (Array.to_slice self.name)
  let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s1
  let out3 := deref_mut_back2 v7
  let (v8, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let s2 ← lift (Array.to_slice self.holders)
  let v9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s2
  let out4 := deref_mut_back3 v9
  let (v10, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out4
  let s3 := alloc.vec.Vec.deref self.pairs
  let s4 ← core.slice.SliceArray.as_flattened s3
  let v11 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v10 s4
  let out5 := deref_mut_back4 v11
  let (v12, deref_mut_back5) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out5
  let s5 := alloc.vec.Vec.deref self.groups
  let s6 ← core.slice.SliceArray.as_flattened s5
  let v13 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v12 s6
  let out6 := deref_mut_back5 v13
  let v14 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out6
  let s7 := alloc.vec.Vec.deref v14
  let «end» ← keys.sum s7
  let (v15, deref_mut_back6) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out6
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) «end»
  let s8 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let v16 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v15 s8
  ok (deref_mut_back6 v16)

/-- [large_engine::keys::{large_engine::keys::Keys}::decode]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.decode
  (b : Slice Std.U8) :
  Result (core.result.Result keys.Keys seed_engine.Abort)
  := do
  let i := Slice.len b
  let i1 ← keys.HEAD + 64#usize
  if i < i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i2 := Slice.len b
    let i3 ← i2 - 64#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b { «end» := i3 }
    let z ← keys.sum s
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let i4 := Slice.len b
    let i5 ← i4 - 64#usize
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i5 }
    let b1 ← seed_engine.hash.same s1 s2
    if b1
    then
      let i6 := Slice.len b
      let i7 ← i6 - 64#usize
      let b2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
          { «end» := i7 }
      let i8 ← Slice.index_usize b2 0#usize
      let i9 ← lift (UScalar.cast .Usize i8)
      let i10 ← Slice.index_usize b2 1#usize
      let i11 ← lift (UScalar.cast .Usize i10)
      let i12 ← Slice.index_usize b2 2#usize
      let i13 ← lift (UScalar.cast .Usize i12)
      let terms ← points.Terms.new i9 i11 i13
      let i14 ← Slice.index_usize b2 3#usize
      let me ← lift (UScalar.cast .Usize i14)
      let i15 ← 32#usize * terms.n
      let «end» ← keys.HEAD + i15
      let b3 ← points.Terms.valid terms
      let good : Bool ←
        if b3
        then
          if me < terms.n
          then
            let i16 := Slice.len b2
            if i16 = «end»
            then ok true
            else
              do
              let i17 := Slice.len b2
              let i18 ← terms.n - 1#usize
              let i19 ← 16#usize * i18
              let i20 ← terms.n - 2#usize
              let i21 ← i19 * i20
              let i22 ← «end» + i21
              ok (i17 = i22)
          else ok false
        else ok false
      if good
      then
        let a1 := Array.repeat 64#usize 0#u8
        let a2 := Array.repeat 64#usize 0#u8
        let a3 := Array.repeat 32#usize 0#u8
        let v ←
          alloc.vec.from_elem (core.clone.CloneArray 32#usize
            core.clone.CloneU8) a3 terms.n
        let a4 := Array.repeat 32#usize 0#u8
        let i16 := Slice.len b2
        let i17 ← i16 - «end»
        let i18 ← i17 / 32#usize
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneArray 32#usize
            core.clone.CloneU8) a4 i18
        let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b2
            { start := 4#usize, «end» := 68#usize }
        let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
        let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut a2)
        let s7 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b2
            { start := 68#usize, «end» := keys.HEAD }
        let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
        let (s9, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
        let (s10, as_flattened_mut_back) ←
          core.slice.SliceArray.as_flattened_mut s9
        let s11 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b2
            { start := keys.HEAD, «end» }
        let s12 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s10 s11
        let (s13, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
        let (s14, as_flattened_mut_back1) ←
          core.slice.SliceArray.as_flattened_mut s13
        let s15 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b2
            { start := «end» }
        let s16 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s14 s15
        let a5 := to_slice_mut_back s5
        let a6 := to_slice_mut_back1 s8
        let s17 := as_flattened_mut_back s12
        let v2 := deref_mut_back s17
        let s18 := as_flattened_mut_back1 s16
        let v3 := deref_mut_back1 s18
        ok (core.result.Result.Ok
          { terms, me, «name» := a5, holders := a6, pairs := v2, groups := v3 })
      else ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [large_engine::keys::{large_engine::keys::Keys}::terms]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.impl.terms (self : keys.Keys) : Result points.Terms := do
  ok self.terms

/-- [large_engine::keys::{large_engine::keys::Keys}::me]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.impl.me (self : keys.Keys) : Result Std.Usize := do
  ok self.me

/-- [large_engine::keys::{large_engine::keys::Keys}::name]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.impl.name
  (self : keys.Keys) : Result (Array Std.U8 64#usize) := do
  ok self.name

/-- [large_engine::keys::{large_engine::keys::Keys}::has_groups]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.has_groups (self : keys.Keys) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global self.groups
  ok (¬ b)

/-- [large_engine::keys::{large_engine::keys::Keys}::among]: loop body 0:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.large_engine.keys.Keys.among_loop0.body
  (self : keys.Keys) (me : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize) (members : alloc.vec.Vec Std.Usize)
  (me1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (keys.Keys × (alloc.vec.Vec Std.Usize) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, members, me1))
  | some i3 =>
    let i4 ←
      points.Terms.number
        { n := me, f := i, slots := i1, base := i2, numbers := a } i3
    let members1 ← alloc.vec.Vec.push members i4
    let i5 ←
      points.Terms.number
        { n := me, f := i, slots := i1, base := i2, numbers := a } i3
    if i5 = self.me
    then ok (cont (iter1, members1, i3))
    else ok (cont (iter1, members1, me1))

/-- [large_engine::keys::{large_engine::keys::Keys}::among]: loop 0:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop]
def _root_.large_engine.keys.Keys.among_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keys.Keys) (me : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.U8 256#usize) (members : alloc.vec.Vec Std.Usize)
  (me1 : Std.Usize) :
  Result (keys.Keys × (alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, members1, me2) => keys.Keys.among_loop0.body self me i i1 i2 a
      iter1 members1 me2)
    (iter, members, me1)

/-- [large_engine::keys::{large_engine::keys::Keys}::among]: loop body 1:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.large_engine.keys.Keys.among_loop1.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (members : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        members i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) pairs i
    let pairs1 := index_mut_back a
    ok (cont (iter1, pairs1))

/-- [large_engine::keys::{large_engine::keys::Keys}::among]: loop 1:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop]
def _root_.large_engine.keys.Keys.among_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (members : alloc.vec.Vec Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, pairs1) => keys.Keys.among_loop1.body v members iter1 pairs1)
    (iter, pairs)

/-- [large_engine::keys::{large_engine::keys::Keys}::among]: loop body 3:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.large_engine.keys.Keys.among_loop2_loop0.body
  (i : Std.Usize) (members : alloc.vec.Vec Std.Usize)
  (groups1 : alloc.vec.Vec (Array Std.U8 3#usize)) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (others : Array Std.Usize 2#usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize) × Std.Usize) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done others)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        3#usize)) groups1 i1
    let i2 ← Array.index_usize a k
    let i3 ← lift (UScalar.cast .Usize i2)
    let number ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        members i3
    if number != i
    then
      let i4 ← lift (UScalar.cast_fromBool .Usize (number > i))
      let i5 ← number - i4
      let a1 ← Array.update others «at» i5
      let at1 ← «at» + 1#usize
      ok (cont (iter1, a1, at1))
    else ok (cont (iter1, others, «at»))

/-- [large_engine::keys::{large_engine::keys::Keys}::among]: loop 3:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop]
def _root_.large_engine.keys.Keys.among_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (members : alloc.vec.Vec Std.Usize)
  (groups1 : alloc.vec.Vec (Array Std.U8 3#usize)) (i1 : Std.Usize)
  (others : Array Std.Usize 2#usize) («at» : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, others1, at1) => keys.Keys.among_loop2_loop0.body i members
      groups1 i1 iter1 others1 at1)
    (iter, others, «at»)

/-- [large_engine::keys::{large_engine::keys::Keys}::among]: loop body 2:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.large_engine.keys.Keys.among_loop2.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (members : alloc.vec.Vec Std.Usize)
  (groups1 : alloc.vec.Vec (Array Std.U8 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i1 =>
    let others := Array.repeat 2#usize 0#usize
    let others1 ←
      keys.Keys.among_loop2_loop0 { start := 0#usize, «end» := 3#usize } i
        members groups1 i1 others 0#usize
    let i2 ← Array.index_usize others1 1#usize
    let i3 ← Array.index_usize others1 1#usize
    let i4 ← i3 - 1#usize
    let i5 ← i2 * i4
    let i6 ← i5 / 2#usize
    let i7 ← Array.index_usize others1 0#usize
    let i8 ← i6 + i7
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i8
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v1 i1
    let v2 := index_mut_back a
    ok (cont (iter1, v2))

/-- [large_engine::keys::{large_engine::keys::Keys}::among]: loop 2:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop]
def _root_.large_engine.keys.Keys.among_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (members : alloc.vec.Vec Std.Usize)
  (groups1 : alloc.vec.Vec (Array Std.U8 3#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v2) => keys.Keys.among_loop2.body i v members groups1 iter1
      v2)
    (iter, v1)

/-- [large_engine::keys::{large_engine::keys::Keys}::among]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.among
  (self : keys.Keys) (terms : points.Terms) : Result (Option keys.Keys) := do
  let members := alloc.vec.Vec.with_capacity Std.Usize terms.n
  let i ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize terms.n 256#usize
  let (self1, members1, me) ←
    keys.Keys.among_loop0 { start := 0#usize, «end» := i } self terms.n 
      terms.f terms.slots terms.base terms.numbers members terms.n
  let b ← points.Terms.valid terms
  if b
  then
    if me = terms.n
    then ok none
    else
      let s := alloc.vec.Vec.deref members1
      let t ← points.Terms.among self1.terms s terms.slots
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          points.Terms.Insts.CoreCmpPartialEqTerms t terms
      if b1
      then ok none
      else
        let b2 ← keys.Keys.has_groups self1
        let groups1 ←
          if b2
          then groups.of terms.n me
          else ok (alloc.vec.Vec.new (Array Std.U8 3#usize))
        let a := Array.repeat 32#usize 0#u8
        let pairs ←
          alloc.vec.from_elem (core.clone.CloneArray 32#usize
            core.clone.CloneU8) a terms.n
        let a1 := Array.repeat 32#usize 0#u8
        let i1 := alloc.vec.Vec.len groups1
        let held ←
          alloc.vec.from_elem (core.clone.CloneArray 32#usize
            core.clone.CloneU8) a1 i1
        let v ←
          keys.Keys.among_loop1 { start := 0#usize, «end» := terms.n }
            self1.pairs members1 pairs
        let i2 := alloc.vec.Vec.len groups1
        let v1 ←
          keys.Keys.among_loop2 { start := 0#usize, «end» := i2 } self1.me
            self1.groups members1 groups1 held
        ok (some { self1 with terms, me, pairs := v, groups := v1 })
  else ok none

/-- [large_engine::keys::{large_engine::keys::Keys}::holders]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.impl.holders
  (self : keys.Keys) : Result (Array Std.U8 64#usize) := do
  ok self.holders

/-- [large_engine::keys::{large_engine::keys::Keys}::layer]: loop body 0:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.large_engine.keys.Keys.layer_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (i4 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (kid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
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
    if l != i4
    then
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v l
      let s ← lift (Array.to_slice a1)
      let s1 ← lift (Array.to_slice kid)
      let s2 ← lift (Array.to_slice ends)
      let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
      let a3 ← seed_engine.hash.short a2 (Rust.toStr "large-engine/layer") s3
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          out
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 l
      let v2 := index_mut_back a3
      let out1 := deref_mut_back v2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::keys::{large_engine::keys::Keys}::layer]: loop 0:
    Source: 'large-engine/src/keys.rs' -/
@[rust_loop]
def _root_.large_engine.keys.Keys.layer_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (i4 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (kid : Array Std.U8 64#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, out1) => keys.Keys.layer_loop.body i i1 i2 i3 a i4 a1 v kid
      iter1 out1)
    (iter, out)

/-- [large_engine::keys::{large_engine::keys::Keys}::layer]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Keys.layer
  (self : keys.Keys) (kid : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let a := Array.repeat 32#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
      self.terms.n
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  keys.Keys.layer_loop { start := 0#usize, «end» := self.terms.n } self.terms.n
    self.terms.f self.terms.slots self.terms.base self.terms.numbers 
    self.me self.name self.pairs kid out

/-- [large_engine::keys::{large_engine::keys::Salt}::draw]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Salt.draw
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize)
  (fresh : Array Std.U8 64#usize) :
  Result keys.Salt
  := do
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice kid)
  let s2 ← lift (Array.to_slice keys1.name)
  let i ← points.Terms.number keys1.terms keys1.me
  let i1 ← lift (UScalar.cast .U8 i)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let bytes ← seed_engine.hash.digest (Rust.toStr "large-engine/salt") s4
  let s5 ← lift (Array.to_slice fresh)
  let b ← keys.blank s5
  let setup1 ←
    if b
    then
      do
      let i2 ← Array.index_usize keys1.name 0#usize
      let i3 ← lift (i2 ^^^ 1#u8)
      Array.update keys1.name 0#usize i3
    else ok keys1.name
  let a ←
    ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) bytes
  ok { kid, setup := setup1, bytes := a }

/-- [large_engine::keys::{large_engine::keys::Salt}::bytes]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Salt.impl.bytes
  (self : keys.Salt) : Result (Array Std.U8 64#usize) := do
  ok self.bytes

/-- [large_engine::keys::{impl core::clone::Clone for large_engine::keys::Request}::clone]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Request.Insts.CoreCloneClone.clone
  (self : keys.Request) : Result keys.Request := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.kid
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.setup
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.body
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize
      core.clone.CloneU8) self.salts
  ok { kid := a, setup := a1, body := v, salts := v1 }

/-- Trait implementation: [large_engine::keys::{impl core::clone::Clone for large_engine::keys::Request}]
    Source: 'large-engine/src/keys.rs' -/
@[reducible]
def _root_.large_engine.keys.Request.Insts.CoreCloneClone : core.clone.Clone keys.Request := {
  clone := keys.Request.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::keys::{impl core::marker::StructuralPartialEq for large_engine::keys::Request}]
    Source: 'large-engine/src/keys.rs' -/
@[reducible]
def _root_.large_engine.keys.Request.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keys.Request := {
}

/-- [large_engine::keys::{impl core::cmp::PartialEq<large_engine::keys::Request> for large_engine::keys::Request}::eq]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Request.Insts.CoreCmpPartialEqRequest.eq
  (self : keys.Request) (other : keys.Request) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.kid
      other.kid
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.setup
        other.setup
    if b1
    then
      let b2 ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.body
          other.body
      if b2
      then
        alloc.vec.partial_eq.PartialEqVec.eq (Array.Insts.CoreCmpPartialEqArray
          64#usize core.cmp.PartialEqU8) self.salts other.salts
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::keys::{impl core::cmp::PartialEq<large_engine::keys::Request> for large_engine::keys::Request}]
    Source: 'large-engine/src/keys.rs' -/
@[reducible]
impl_def keys.Request.Insts.CoreCmpPartialEqRequest : core.cmp.PartialEq
  keys.Request keys.Request := {
  eq := keys.Request.Insts.CoreCmpPartialEqRequest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keys.Request.Insts.CoreCmpPartialEqRequest
}

/-- [large_engine::keys::{impl core::cmp::Eq for large_engine::keys::Request}::assert_fields_are_eq]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Request.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keys.Request) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::keys::{impl core::cmp::Eq for large_engine::keys::Request}]
    Source: 'large-engine/src/keys.rs' -/
@[reducible]
def _root_.large_engine.keys.Request.Insts.CoreCmpEq : core.cmp.Eq keys.Request := {
  partialEqInst := keys.Request.Insts.CoreCmpPartialEqRequest
  assert_fields_are_eq := keys.Request.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::keys::{large_engine::keys::Request}::encode]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Request.encode
  (self : keys.Request) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.body
  let i1 ← 132#usize + i
  let i2 := alloc.vec.Vec.len self.salts
  let i3 ← 64#usize * i2
  let i4 ← i1 + i3
  let out := alloc.vec.Vec.with_capacity Std.U8 i4
  let s ← lift (Array.to_slice self.kid)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice self.setup)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let i5 := alloc.vec.Vec.len self.body
  let i6 ← lift (UScalar.cast .U32 i5)
  let a ← lift (core.num.U32.to_le_bytes i6)
  let s2 ← lift (Array.to_slice a)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 := alloc.vec.Vec.deref self.body
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
  let s4 := alloc.vec.Vec.deref self.salts
  let s5 ← core.slice.SliceArray.as_flattened s4
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s5

/-- [large_engine::keys::{large_engine::keys::Request}::decode]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Request.decode
  (b : Slice Std.U8) (n : Std.Usize) :
  Result (core.result.Result keys.Request seed_engine.Abort)
  := do
  let i := Slice.len b
  let i1 ← 64#usize * n
  let i2 ← 132#usize + i1
  if i < i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i3 ← Slice.index_usize b 128#usize
    let i4 ← Slice.index_usize b 129#usize
    let i5 ← Slice.index_usize b 130#usize
    let i6 ← Slice.index_usize b 131#usize
    let i7 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i3, i4, i5, i6 ]))
    let len ← lift (UScalar.cast .Usize i7)
    let i8 := Slice.len b
    let i9 ← i8 - 132#usize
    let i10 ← 64#usize * n
    let i11 ← i9 - i10
    if i11 != len
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let a := Array.repeat 64#usize 0#u8
      let a1 := Array.repeat 64#usize 0#u8
      let i12 ← 132#usize + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 132#usize, «end» := i12 }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let a2 := Array.repeat 64#usize 0#u8
      let v1 ←
        alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8)
          a2 n
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
          { «end» := 64#usize }
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
      let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
      let s5 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 64#usize, «end» := 128#usize }
      let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
      let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
      let (s8, as_flattened_mut_back) ←
        core.slice.SliceArray.as_flattened_mut s7
      let i13 ← 132#usize + len
      let s9 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := i13 }
      let s10 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s8 s9
      let a3 := to_slice_mut_back s3
      let a4 := to_slice_mut_back1 s6
      let s11 := as_flattened_mut_back s10
      let v2 := deref_mut_back s11
      ok (core.result.Result.Ok
        { kid := a3, setup := a4, body := v, salts := v2 })

/-- [large_engine::keys::{large_engine::keys::Request}::name]:
    Source: 'large-engine/src/keys.rs' -/
def _root_.large_engine.keys.Request.name
  (self : keys.Request) (plan : program.Plan) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← program.Plan.digest plan
  let s ← lift (Array.to_slice a)
  let v ← keys.Request.encode self
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "large-engine/name") s2

end large_engine
