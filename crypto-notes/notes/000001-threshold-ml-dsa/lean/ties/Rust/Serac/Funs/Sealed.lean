-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.View
import Rust.Serac.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::sealed::cover]: loop body 0:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop_body]
def _root_.serac.sealed.cover_loop.body
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) pad
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← Slice.index_usize message i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update message i i3
    ok (cont (iter1, s))

/-- [serac::sealed::cover]: loop 0:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop]
def _root_.serac.sealed.cover_loop
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, message1) => sealed.cover_loop.body pad iter1 message1)
    (iter, message)

/-- [serac::sealed::cover]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.cover
  (limits : view.Limits) (p : (Std.U32 × (Array Std.U8 64#usize)))
  (step : Std.Usize) (j : Std.Usize) (tags : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let (signers, d) := p
  let s ← lift (core.num.U32.to_le_bytes signers)
  let i := Slice.len message
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← rule.SEALS
  let b ← view.Limits.holds limits i1
  let read ← if b
             then ok (Slice.len tags)
             else ok 0#usize
  let i2 ← Array.index_usize s 0#usize
  let i3 ← Array.index_usize s 1#usize
  let i4 ← Array.index_usize s 2#usize
  let i5 ← Array.index_usize s 3#usize
  let i6 ← lift (UScalar.cast .U8 step)
  let i7 ← lift (UScalar.cast .U8 j)
  let s1 ←
    lift (Array.to_slice (Array.make 6#usize [ i2, i3, i4, i5, i6, i7 ]))
  let s2 ← lift (Array.to_slice d)
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) tags { «end» := read }
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let s5 ← seed_engine.hash.oracle (Rust.toStr "serac/seal") s4
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
  let i8 := Slice.len message
  let v2 := deref_mut_back1 s7
  let pad1 := deref_mut_back v2
  sealed.cover_loop { start := 0#usize, «end» := i8 } message pad1

/-- [serac::sealed::open]: loop body 1:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop_body]
def _root_.serac.sealed.open_loop0_loop0.body
  (answers : Slice (alloc.vec.Vec Std.U8)) (tail : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tags : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some l =>
    if l != j
    then
      let v ← Slice.index_usize answers l
      let i := alloc.vec.Vec.len v
      let i1 ← i - tail
      let i2 ← lift (UScalar.cast_fromBool .Usize (j > l))
      let i3 ← j - i2
      let i4 ← 32#usize * i3
      let «at» ← i1 + i4
      let v1 ← Slice.index_usize answers l
      let i5 ← «at» + 32#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v1 { start := «at», «end» := i5 }
      let tags1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s
      ok (cont (iter1, tags1))
    else ok (cont (iter1, tags))

/-- [serac::sealed::open]: loop 1:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop]
def _root_.serac.sealed.open_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (tail : Std.Usize) (j : Std.Usize)
  (tags : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, tags1) => sealed.open_loop0_loop0.body answers tail j iter1
      tags1)
    (iter, tags)

/-- [serac::sealed::open]: loop body 0:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop_body]
def _root_.serac.sealed.open_loop0.body
  (p : profile.Profile) (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i : Std.U64) (o : Option (Array Std.U8 64#usize)) (i1 : Std.U32)
  (a : Array Std.U8 64#usize) (step : Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.Usize)
  (tail : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some j =>
    let tags := alloc.vec.Vec.with_capacity Std.U8 tail
    let i2 := alloc.vec.Vec.len all
    let tags1 ←
      sealed.open_loop0_loop0 { start := 0#usize, «end» := i2 } answers tail j
        tags
    let v2 ← Slice.index_usize answers j
    let v3 ← Slice.index_usize answers j
    let i3 := alloc.vec.Vec.len v3
    let i4 ← i3 - tail
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v2 { «end» := i4 }
    let plain ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    let s1 := alloc.vec.Vec.deref tags1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut plain)
    let s3 ←
      sealed.cover
        { profile := p, window := v, slots := v1, without := i, kid := o } (i1,
        a) step i5 s1 s2
    let plain1 := deref_mut_back s3
    let out1 ← alloc.vec.Vec.push out plain1
    ok (cont (iter1, out1))

/-- [serac::sealed::open]: loop 0:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop]
def _root_.serac.sealed.open_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i : Std.U64) (o : Option (Array Std.U8 64#usize)) (i1 : Std.U32)
  (a : Array Std.U8 64#usize) (step : Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (tail : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => sealed.open_loop0.body p v v1 i o i1 a step answers
      all tail iter1 out1)
    (iter, out)

/-- [serac::sealed::open]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.open
  (limits : view.Limits) (view1 : (Std.U32 × (Array Std.U8 64#usize)))
  (step : Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let (i, a) := view1
  let b ← sealed.Profile.seals limits.profile step
  if b
  then
    let all ← seed_engine.program.members i
    let i1 := Slice.len answers
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i1
    let i2 := alloc.vec.Vec.len all
    let i3 ← i2 - 1#usize
    let tail ← 32#usize * i3
    let i4 := alloc.vec.Vec.len all
    sealed.open_loop0 { start := 0#usize, «end» := i4 } limits.profile
      limits.window limits.slots limits.without limits.kid i a step answers all
      out tail
  else
    alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec core.clone.CloneU8)
      answers

/-- [serac::sealed::{serac::sign::Step}::tag]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Step.tag
  (self : sign.Step) (kid : Array Std.U8 64#usize)
  (key1 : Array Std.U8 32#usize) (step : Std.Usize) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice kid)
  let s1 ← lift (Array.to_slice self.d)
  let i ← lift (UScalar.cast .U8 step)
  let i1 ← lift (UScalar.cast .U8 «from»)
  let i2 ← lift (UScalar.cast .U8 «to»)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ i, i1, i2 ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.short key1 (Rust.toStr "serac/seal-tag") s3

/-- [serac::sealed::{serac::sign::Step}::seal]: loop body 0:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop_body]
def _root_.serac.sealed.Step.seal_loop0.body
  (i : Std.U32) (a : Array Std.U8 64#usize) (kid : Array Std.U8 64#usize)
  (me : Std.Usize) (layer : Slice (Array Std.U8 32#usize)) (step : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tags : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some i1 =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) tags
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i1
    let a1 ← Slice.index_usize layer i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i1
    let a2 ← sealed.Step.tag { signers := i, d := a } kid a1 step i3 me
    let s ← lift (Array.to_slice a2)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let tags1 := deref_mut_back v1
    ok (cont (iter1, tags1))

/-- [serac::sealed::{serac::sign::Step}::seal]: loop 0:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop]
def _root_.serac.sealed.Step.seal_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (a : Array Std.U8 64#usize) (kid : Array Std.U8 64#usize) (me : Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) (step : Std.Usize)
  (others : alloc.vec.Vec Std.Usize)
  (tags : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, tags1) => sealed.Step.seal_loop0.body i a kid me layer step
      others iter1 tags1)
    (iter, tags)

/-- [serac::sealed::{serac::sign::Step}::seal]: loop body 1:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop_body]
def _root_.serac.sealed.Step.seal_loop1.body
  (i : Std.U32) (a : Array Std.U8 64#usize) (kid : Array Std.U8 64#usize)
  (me : Std.Usize) (layer : Slice (Array Std.U8 32#usize)) (step : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i1
    let a1 ← Slice.index_usize layer i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i1
    let a2 ← sealed.Step.tag { signers := i, d := a } kid a1 step me i3
    let s ← lift (Array.to_slice a2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [serac::sealed::{serac::sign::Step}::seal]: loop 1:
    Source: 'serac/src/sealed.rs' -/
@[rust_loop]
def _root_.serac.sealed.Step.seal_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (a : Array Std.U8 64#usize) (kid : Array Std.U8 64#usize) (me : Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) (step : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (others : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sealed.Step.seal_loop1.body i a kid me layer step
      others iter1 out1)
    (iter, out)

/-- [serac::sealed::{serac::sign::Step}::seal]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Step.seal
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (step : Std.Usize) (p : ((alloc.vec.Vec Std.U8) × Std.Usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (out, «from») := p
  let b ← sealed.Profile.seals limits.profile step
  if b
  then
    let i ← 1#u32 <<< share.me
    let i1 ← lift (~~~ i)
    let i2 ← lift (self.signers &&& i1)
    let others ← seed_engine.program.members i2
    let i3 := alloc.vec.Vec.len others
    let i4 ← 32#usize * i3
    let v := alloc.vec.Vec.with_capacity Std.U8 i4
    let tags ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i5 := alloc.vec.Vec.len others
    let tags1 ←
      sealed.Step.seal_loop0 { start := 0#usize, «end» := i5 } self.signers
        self.d share.group.kid share.me layer step others tags
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) tags1
    let s := alloc.vec.Vec.deref v1
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out { start := «from» }
    let s2 ← sealed.cover limits (self.signers, self.d) step share.me s s1
    let i6 := alloc.vec.Vec.len others
    let out1 := index_mut_back s2
    let out2 ←
      sealed.Step.seal_loop1 { start := 0#usize, «end» := i6 } self.signers
        self.d share.group.kid share.me layer step out1 others
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out2 { start := «from» }
    ct.open_slice core.marker.CopyU8 s3
    ok out2
  else ok out

end serac
