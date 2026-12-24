-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
import Rust.FrazilLarge.Funs.Key
import Rust.FrazilLarge.Funs.Profile
import Rust.FrazilLarge.Funs.View
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::dealer::meets]: loop body 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.meets_loop.body
  (gamma : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (spread : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spread)
  | some i =>
    let i1 ← Array.index_usize gamma i
    let i2 ← Array.index_usize gamma i
    let i3 ← lift (core.num.I64.wrapping_mul i1 i2)
    let spread1 ← lift (core.num.I64.wrapping_add spread i3)
    ok (cont (iter1, spread1))

/-- [frazil_large::dealer::meets]: loop 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.meets_loop
  (iter : core.ops.range.Range Std.Usize) (gamma : Array Std.I64 128#usize)
  (spread : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, spread1) => dealer.meets_loop.body gamma iter1 spread1)
    (iter, spread)

/-- [frazil_large::dealer::meets]:
    Source: 'frazil-large/src/lib.rs' -/
def _root_.frazil_large.dealer.meets (gamma : Array Std.I64 128#usize) : Result Bool := do
  let spread ←
    dealer.meets_loop { start := 1#usize, «end» := profile.GAMMA } gamma 0#i64
  let i ← Array.index_usize key.CAPS 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← Array.index_usize gamma 0#usize
  let i3 ← lift (core.num.I64.wrapping_sub i1 i2)
  let i4 ← Array.index_usize key.CAPS 1#usize
  let i5 ← lift (UScalar.hcast .I64 i4)
  let i6 ← lift (core.num.I64.wrapping_sub i5 spread)
  let i7 ← lift (i3 ||| i6)
  let i8 ← i7 >>> 63#i32
  ok (i8 = 0#i64)

/-- [frazil_large::dealer::correlation]: loop body 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.correlation_loop0_loop0.body
  (s : Slice Std.I64) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let b ← «at» % 256#usize
    let i1 ← Array.index_usize profile.PLACES 0#usize
    let weight ← if «at» < i1
                 then ok 1#i64
                 else ok 12#i64
    let i2 ← Slice.index_usize s «at»
    let i3 ← «at» - b
    let i4 ← b + i
    let i5 ← i4 % 256#usize
    let i6 ← i3 + i5
    let i7 ← Slice.index_usize s i6
    let term ← lift (core.num.I64.wrapping_mul i2 i7)
    let i8 ← Array.index_usize out i
    let i9 ← b + i
    let weight1 ← if i9 < 256#usize
                  then ok weight
                  else -. weight
    let i10 ← lift (core.num.I64.wrapping_mul term weight1)
    let i11 ← lift (core.num.I64.wrapping_add i8 i10)
    let a ← Array.update out i i11
    ok (cont (iter1, a))

/-- [frazil_large::dealer::correlation]: loop 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.correlation_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.I64)
  (out : Array Std.I64 128#usize) (i : Std.Usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, out1) => dealer.correlation_loop0_loop0.body s i iter1 out1)
    (iter, out)

/-- [frazil_large::dealer::correlation]: loop body 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.correlation_loop0.body
  (s : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      dealer.correlation_loop0_loop0
        { start := 0#usize, «end» := profile.BOTH } s out i
    ok (cont (iter1, out1))

/-- [frazil_large::dealer::correlation]: loop 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.correlation_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.I64)
  (out : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, out1) => dealer.correlation_loop0.body s iter1 out1)
    (iter, out)

/-- [frazil_large::dealer::correlation]:
    Source: 'frazil-large/src/lib.rs' -/
def _root_.frazil_large.dealer.correlation
  (s : Slice Std.I64) : Result (Array Std.I64 128#usize) := do
  let out := Array.repeat 128#usize 0#i64
  dealer.correlation_loop0 { start := 0#usize, «end» := profile.GAMMA } s out

/-- [frazil_large::dealer::share]: loop body 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.share_loop0.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (known : large_engine.base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (large_engine.base.Planes B Clause0_Word)) (mldsa.keccak.Stream ×
    (large_engine.base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, known))
  | some c =>
    let (s1, plane_mut_back) ←
      large_engine.base.Planes.plane_mut large_enginebaseBaseInst known c
    let r ← large_enginebaseBaseInst.RING
    let i1 ← large_engine.base.Ring.bits r
    let (s2, s3) ← large_enginebaseBaseInst.draw s s1 i i1
    let known1 := plane_mut_back s3
    ok (cont (iter1, s2, known1))

/-- [frazil_large::dealer::share]: loop 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.share_loop0
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : mldsa.keccak.Stream) (known : large_engine.base.Planes B Clause0_Word) :
  Result (mldsa.keccak.Stream × (large_engine.base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, s1, known1) => dealer.share_loop0.body
      large_enginebaseBaseInst i iter1 s1 known1)
    (iter, s, known)

/-- [frazil_large::dealer::share]: loop body 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.share_loop1.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some i4 =>
    let a1 ←
      large_engine.points.Terms.slot large_enginebaseBaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } i4
    let nodes1 ← alloc.vec.Vec.push nodes a1
    ok (cont (iter1, nodes1))

/-- [frazil_large::dealer::share]: loop 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.share_loop1
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, nodes1) => dealer.share_loop1.body large_enginebaseBaseInst i
      i1 i2 i3 a iter1 nodes1)
    (iter, nodes)

/-- [frazil_large::dealer::share]: loop body 2:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.share_loop2.body
  (iter : core.ops.range.Range Std.Usize) (holders : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holders)
  | some j =>
    let holders1 ← alloc.vec.Vec.push holders j
    ok (cont (iter1, holders1))

/-- [frazil_large::dealer::share]: loop 2:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.share_loop2
  (iter : core.ops.range.Range Std.Usize) (holders : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, holders1) => dealer.share_loop2.body iter1 holders1)
    (iter, holders)

/-- [frazil_large::dealer::share]: loop body 3:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.share_loop3.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (p : profile.Profile) (i : Std.Usize)
  (i1 : Std.Usize) (w : Std.Usize) (words : Std.Usize)
  (known : large_engine.base.Planes B Clause0_Word)
  (rest : large_engine.base.Planes B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (large_engine.base.Planes B Clause0_Word)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (large_engine.base.Planes B Clause0_Word))) (alloc.vec.Vec
    (large_engine.base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let («from», «at») ←
      if j < p.terms.f
      then do
           let i2 ← j * w
           let i3 ← i + i2
           ok (known, i3)
      else do
           let i2 ← j - p.terms.f
           let i3 ← i2 * w
           ok (rest, i3)
    let i2 ← «at» * words
    let i3 ← «at» + w
    let i4 ← i3 * words
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_Word) «from».data { start := i2, «end» := i4 }
    let v ←
      alloc.slice.Slice.to_vec
        large_enginebaseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
        s
    let out1 ←
      alloc.vec.Vec.push out ({ planes := w, count := i1, data := v } :
        large_engine.base.Planes B Clause0_Word)
    ok (cont (iter1, out1))

/-- [frazil_large::dealer::share]: loop 3:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.share_loop3
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (p : profile.Profile)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (w : Std.Usize) (words : Std.Usize)
  (out : alloc.vec.Vec (large_engine.base.Planes B Clause0_Word))
  (known : large_engine.base.Planes B Clause0_Word)
  (rest : large_engine.base.Planes B Clause0_Word) :
  Result (alloc.vec.Vec (large_engine.base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, out1) => dealer.share_loop3.body large_enginebaseBaseInst p i
      i1 w words known rest iter1 out1)
    (iter, out)

/-- [frazil_large::dealer::share]:
    Source: 'frazil-large/src/lib.rs' -/
def _root_.frazil_large.dealer.share
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (p : profile.Profile)
  (slots : large_engine.base.Planes B Clause0_Word) (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (large_engine.base.Planes B Clause0_Word)) ×
    mldsa.keccak.Stream)
  := do
  let r ← large_enginebaseBaseInst.RING
  let w ← large_engine.base.Ring.planes r
  let words ← large_engine.base.Planes.words large_enginebaseBaseInst slots
  let holders := alloc.vec.Vec.with_capacity Std.Usize p.terms.n
  let out :=
    alloc.vec.Vec.with_capacity (large_engine.base.Planes B Clause0_Word)
      p.terms.n
  let i ← p.terms.f * w
  let i1 ← slots.planes + i
  let known ←
    large_engine.base.Planes.new large_enginebaseBaseInst i1 slots.count
  let i2 := alloc.vec.Vec.len slots.data
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Clause0_Word) known.data { «end» := i2 }
  let s2 := alloc.vec.Vec.deref slots.data
  let s3 ←
    core.slice.Slice.copy_from_slice
      large_enginebaseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s1
      s2
  let v := index_mut_back s3
  let (s4, known1) ←
    dealer.share_loop0 large_enginebaseBaseInst
      { start := slots.planes, «end» := known.planes } slots.count s
      { known with data := v }
  let i3 ← slots.planes / w
  let nodes ←
    dealer.share_loop1 large_enginebaseBaseInst
      { start := 0#usize, «end» := i3 } p.terms.n p.terms.f p.terms.slots
      p.terms.base p.terms.numbers (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let holders1 ←
    dealer.share_loop2 { start := 0#usize, «end» := p.terms.n } holders
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) holders1 { «end» := p.terms.f }
  let v1 ← view.nodes large_enginebaseBaseInst p s5
  let s6 := alloc.vec.Vec.deref v1
  let nodes1 ←
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 8#usize
      core.clone.CloneU64) nodes s6
  let s7 := alloc.vec.Vec.deref nodes1
  let s8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.Usize) holders1 { start := p.terms.f }
  let v2 ← view.nodes large_enginebaseBaseInst p s8
  let s9 := alloc.vec.Vec.deref v2
  let weights ← large_engine.points.lagrange large_enginebaseBaseInst s7 s9
  let s10 := alloc.vec.Vec.deref weights
  let i4 := alloc.vec.Vec.len nodes1
  let m ← large_engine.points.expand large_enginebaseBaseInst s10 i4
  let rest ← large_engine.base.Matrix.times large_enginebaseBaseInst m known1
  let out1 ←
    dealer.share_loop3 large_enginebaseBaseInst p
      { start := 0#usize, «end» := p.terms.n } slots.planes slots.count w words
      out known1 rest
  ok (out1, s4)

/-- [frazil_large::key::{frazil_large::key::Group}::parts]:
    Source: 'frazil-large/src/lib.rs' -/
def _root_.frazil_large.key.Group.parts
  (self : key.Group) :
  Result ((Array Std.U8 64#usize) × mldsa.ring.Matrix)
  := do
  ok (self.setup, self.a)

/-- [frazil_large::key::{frazil_large::key::Share}::parts]:
    Source: 'frazil-large/src/lib.rs' -/
def _root_.frazil_large.key.Share.parts
  (self : key.Share) :
  Result (Std.Usize × (Array Std.U8 32#usize) × key.Vectors)
  := do
  ok (self.me, self.own, self.vectors)

end frazil_large
