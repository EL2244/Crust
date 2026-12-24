-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.AllocSrcVecMod
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Coins
import Rust.MoulinMajority.Funs.Engine
import Rust.MoulinMajority.Funs.Extension
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.PackedDealing
import Rust.MoulinMajority.Funs.PackedLayout
import Rust.MoulinMajority.Funs.Plain
import Rust.MoulinMajority.Funs.Prepare
import Rust.MoulinMajority.Funs.Relations
import Rust.MoulinMajority.Funs.Rounding
import Rust.MoulinMajority.Funs.Wire
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::outputs]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.impl.outputs
  (self : packed.Packed) : Result prepare.Outputs := do
  ok self.outputs

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::results]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.results_loop0.body
  (c : coins.Coins) (iter : core.ops.range.Range Std.Usize) (w : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some c1 =>
    let f ← coins.Coins.in_range c c1
    let r ← relations.Relations.close w.relations f moulin_core.field.Fp.ZERO
    ok (cont (iter1, { w with relations := r }))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::results]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.results_loop0
  (iter : core.ops.range.Range Std.Usize) (w : coins.Work) (c : coins.Coins) :
  Result coins.Work
  := do
  loop
    (fun (iter1, w1) => packed.Packed.results_loop0.body c iter1 w1)
    (iter, w)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::results]: loop body 2:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.results_loop1_loop0.body
  (tied : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (w : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) tied
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let r ← relations.Relations.close w.relations f moulin_core.field.Fp.ZERO
    ok (cont (iter1, { w with relations := r }))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::results]: loop 2:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.results_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (w : coins.Work)
  (tied : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result coins.Work
  := do
  loop
    (fun (iter1, w1) => packed.Packed.results_loop1_loop0.body tied iter1 w1)
    (iter, w)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::results]: loop body 1:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.results_loop1.body
  (c : coins.Coins) (iter : core.ops.range.Range Std.Usize) (w : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some c1 =>
    let tied ← coins.Coins.tied c c1
    let i ← coins.TIED
    let w1 ←
      packed.Packed.results_loop1_loop0 { start := 0#usize, «end» := i } w tied
    ok (cont (iter1, w1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::results]: loop 1:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.results_loop1
  (iter : core.ops.range.Range Std.Usize) (w : coins.Work) (c : coins.Coins) :
  Result coins.Work
  := do
  loop
    (fun (iter1, w1) => packed.Packed.results_loop1.body c iter1 w1)
    (iter, w)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::results]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.results (self : packed.Packed) : Result packed.Packed := do
  let i ← 2#usize * self.l.groups
  let w ←
    packed.Packed.results_loop0 { start := 0#usize, «end» := i } self.work
      self.coins
  let i1 ← 2#usize * self.l.groups
  let w1 ←
    packed.Packed.results_loop1 { start := 0#usize, «end» := i1 } w self.coins
  let c ← coins.Coins.Insts.CoreDefaultDefault.default
  ok { self with work := w1, coins := c }

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::holds]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.holds (self : packed.Packed) : Result Bool := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.kept
  let b ← alloc.vec.Vec.is_empty Global v
  ok (¬ b)

/-- [moulin_majority::packed::none]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.none
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec T))
  := do
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new T)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonce]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.nonce_loop.body
  (self : packed.Packed) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let a ← packed.layout.Layout.coordinate self.l i g
    let p ← Array.index_usize a 0#usize
    let s ← Array.index_usize a 1#usize
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.nonces
    let i1 ← self.l.b * s
    let i2 ← i1 + p
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i2
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f
    ok (cont (iter1, out1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonce]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.nonce_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.Packed)
  (i : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => packed.Packed.nonce_loop.body self i iter1 out1)
    (iter, out)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonce]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.nonce
  (self : packed.Packed) (i : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let out ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let b ← packed.Packed.holds self
  let i1 ← if b
           then ok moulin_core.dist.COORDINATES
           else ok 0#usize
  packed.Packed.nonce_loop { start := 0#usize, «end» := i1 } self i out

/-- [moulin_majority::packed::take]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.take_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (places : alloc.vec.Vec Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize) (into : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places x
    let t ← Slice.index_usize into i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) values
    let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v x
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places x
    let s ← Slice.update into i1 t2
    ok (cont (iter1, s))

/-- [moulin_majority::packed::take]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.take_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (into : Slice F)
  (places : alloc.vec.Vec Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, into1) => packed.take_loop.body moulin_corefieldScalarInst
      places values iter1 into1)
    (iter, into)

/-- [moulin_majority::packed::take]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.take
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (l : packed.layout.Layout) (landed : wire.Landed)
  (n : Std.Usize) (v : Std.Usize) (into : Slice F) :
  Result (Slice F)
  := do
  let field ← if n = 7#usize
              then ok 1#usize
              else ok 0#usize
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      landed.fields field
  let form ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.pack.Vector)) f.given ch.me
  let places ← packed.layout.Layout.got l ch.group n v ch.me
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.pack.Vector) form { «end» := v }
  let start ← moulin_core.pack.len s
  let s1 ← wire.Cut.at landed.private field
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.pack.Vector) form v
  let i ← moulin_core.pack.Vector.len v1
  let i1 ← start + i
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) s1 { start, «end» := i1 }
  let v2 ← moulin_core.pack.read_values moulin_corefieldScalarInst s2
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v2
  let i2 := alloc.vec.Vec.len places
  packed.take_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i2 }
    into places values

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::correlate]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.correlate_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (a : Array Std.Usize 2#usize)
  (a1 : Array Std.Usize 3#usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (a2 : rounding.Audit) (iter : core.ops.range.Range Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s2)
  | some n =>
    let s3 ← n / i4
    let p ← n % i4
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let s4 := alloc.vec.Vec.deref a2.live
    let i10 ←
      packed.layout.Layout.tied_of
        {
          k := i,
          d := i1,
          c := i2,
          groups := i3,
          b := i4,
          width := i5,
          roots := i6,
          mixing := i7,
          tied := i8,
          candidates := i9,
          pieces := a,
          counts := a1
        } s4 6#usize p
    let i11 ←
      packed.layout.Layout.tie_at
        {
          k := i,
          d := i1,
          c := i2,
          groups := i3,
          b := i4,
          width := i5,
          roots := i6,
          mixing := i7,
          tied := i8,
          candidates := i9,
          pieces := a,
          counts := a1
        } i10 s3
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i11
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let i12 ← i * p
    let i13 ← i12 + s3
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i13
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let s5 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes s2 f2
    ok (cont (iter1, s5))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::correlate]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.correlate_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 3#usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (a2 : rounding.Audit) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s3) => packed.Packed.correlate_loop0.body i i1 i2 i3 i4 i5 i6
      i7 i8 i9 a a1 s s1 a2 iter1 s3)
    (iter, s2)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::correlate]: loop body 2:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.correlate_loop1_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (p : moulin_core.params.Params) (first : Std.Usize)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i : Std.Usize)
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (r : relations.Relations) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relations.Relations)
    relations.Relations)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some x =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
    let s1 := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mask
    let s2 := alloc.vec.Vec.deref v1
    let r1 ← plain.correlation r p s1 s2 x
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← first + moulin_core.dist.COORDINATES
    let i2 ← moulin_core.ntt.N * i
    let i3 ← i1 + i2
    let i4 ← i3 + x
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i4
    let r2 ← relations.Relations.close r1 moulin_core.field.Fp.ZERO f
    ok (cont (iter1, r2))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::correlate]: loop 2:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.correlate_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : relations.Relations) (p : moulin_core.params.Params) (first : Std.Usize)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i : Std.Usize)
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result relations.Relations
  := do
  loop
    (fun (iter1, r1) => packed.Packed.correlate_loop1_loop0.body s p first mask
      i slots iter1 r1)
    (iter, r)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::correlate]: loop body 1:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.correlate_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (a : Array Std.Usize 2#usize)
  (a1 : Array Std.Usize 3#usize) (w : coins.Work)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (c : coins.Coins)
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.Fq) (o : prepare.Outputs)
  (e : extension.Ext moulin_core.field.Fp 8#usize)
  (v1 : alloc.vec.Vec packed.verify.Part)
  (v2 : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
  (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize))
  (s10 : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s11 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a2 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (p : moulin_core.params.Params) (first : Std.Usize)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (r : relations.Relations) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relations.Relations)
    relations.Relations)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done r)
  | some i10 =>
    let slots ←
      packed.Packed.nonce
        {
          l :=
            {
              k := i,
              d := i1,
              c := i2,
              groups := i3,
              b := i4,
              width := i5,
              roots := i6,
              mixing := i7,
              tied := i8,
              candidates := i9,
              pieces := a,
              counts := a1
            },
          work := w,
          given := s,
          kept := s1,
          kept_q := s2,
          given_kept := s3,
          covers := s4,
          sums := s5,
          mixed := s6,
          coins := c,
          nonces := s7,
          tied := s8,
          second := r,
          correlations := s9,
          images := v,
          outputs := o,
          sigma := e,
          parts := v1,
          folded := v2,
          z := s10,
          h := s11,
          fits := a2
        } i10
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
    let (s12, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
    let s13 ← moulin_core.ntt.forward_each s12
    let v4 := deref_mut_back1 s13
    let slots1 := deref_mut_back v4
    let r1 ←
      packed.Packed.correlate_loop1_loop0
        { start := 0#usize, «end» := moulin_core.ntt.N } s1 r p first mask i10
        slots1
    ok (cont (iter1, r1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::correlate]: loop 1:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.correlate_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 3#usize) (w : coins.Work)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (c : coins.Coins)
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : relations.Relations)
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.Fq) (o : prepare.Outputs)
  (e : extension.Ext moulin_core.field.Fp 8#usize)
  (v1 : alloc.vec.Vec packed.verify.Part)
  (v2 : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
  (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize))
  (s10 : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s11 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a2 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (p : moulin_core.params.Params) (first : Std.Usize)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result relations.Relations
  := do
  loop
    (fun (iter1, r1) => packed.Packed.correlate_loop1.body i i1 i2 i3 i4 i5 i6
      i7 i8 i9 a a1 w s s1 s2 s3 s4 s5 s6 c s7 s8 s9 v o e v1 v2 s10 s11 a2 p
      first mask iter1 r1)
    (iter, r)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::correlate]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.correlate
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed) :
  Result packed.Packed
  := do
  let first ← packed.layout.Layout.rest self.l true
  let i ← self.l.k * self.l.b
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s2 ←
    packed.take moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e.ch 
      self.l landed 6#usize 1#usize s1
  let i1 ← self.l.k * self.l.b
  let v2 := deref_mut_back1 s2
  let s3 := deref_mut_back v2
  let s4 ←
    packed.Packed.correlate_loop0 { start := 0#usize, «end» := i1 } self.l.k
      self.l.d self.l.c self.l.groups self.l.b self.l.width self.l.roots
      self.l.mixing self.l.tied self.l.candidates self.l.pieces self.l.counts
      self.kept s3 self.nonces e.audit
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.kept
  let i2 ← first + moulin_core.dist.COORDINATES
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v3 { start := first, «end» := i2 }
  let v4 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s5
  let mask ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
  let (v5, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mask
  let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let s7 ← moulin_core.ntt.forward_each s6
  let v6 := deref_mut_back3 s7
  let mask1 := deref_mut_back2 v6
  let r ←
    packed.Packed.correlate_loop1
      { start := 0#usize, «end» := e.task.attempts } self.l.k self.l.d 
      self.l.c self.l.groups self.l.b self.l.width self.l.roots self.l.mixing
      self.l.tied self.l.candidates self.l.pieces self.l.counts self.work
      self.given self.kept self.kept_q s3 self.covers self.sums self.mixed
      self.coins s4 self.tied self.second self.correlations self.images
      self.outputs self.sigma self.parts self.folded self.z self.h self.fits
      e.params first mask1
  ok { self with given_kept := s3, nonces := s4, second := r }

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::in_block]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.in_block
  (self : packed.Packed) (n : Std.Usize) (e : Std.Usize) (p : Std.Usize) :
  Result Std.Usize
  := do
  let block ← moulin_core.hadamard.PALEY * self.l.c
  let i ← p / block
  let i1 ← n * i
  let i2 ← i1 + e
  let i3 ← block * i2
  let i4 ← p % block
  i3 + i4

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonces]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.impl.nonces_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (a : Array Std.Usize 2#usize)
  (a1 : Array Std.Usize 3#usize) (w : coins.Work)
  (given : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (coins.Work × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, s))
  | some p =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w.plain
    let i10 ←
      packed.layout.Layout.mix_at
        {
          k := i,
          d := i1,
          c := i2,
          groups := i3,
          b := i4,
          width := i5,
          roots := i6,
          mixing := i7,
          tied := i8,
          candidates := i9,
          pieces := a,
          counts := a1
        } p
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i10
    let f1 ← Slice.index_usize given p
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let s1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes s f2
    ok (cont (iter1, s1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonces]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.impl.nonces_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 3#usize) (w : coins.Work)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (given : Slice moulin_core.field.Fp) :
  Result (coins.Work × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, s1) => packed.Packed.impl.nonces_loop0.body i i1 i2 i3 i4 i5
      i6 i7 i8 i9 a a1 w given iter1 s1)
    (iter, s)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonces]: loop body 2:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.impl.nonces_loop1_loop0.body
  (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (p : Std.Usize) (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some x =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← u % moulin_core.hadamard.PALEY
    let i2 ← u - i1
    let i3 ← i2 + x
    let i4 ← i * i3
    let i5 ← p % i
    let i6 ← i4 + i5
    let value ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i6
    let a ← moulin_core.hadamard.PAL
    let i7 ← u % moulin_core.hadamard.PALEY
    let a1 ← Array.index_usize a i7
    let i8 ← Array.index_usize a1 x
    if i8 = 1#i64
    then
      let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum value
      ok (cont (iter1, sum1))
    else
      let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub sum value
      ok (cont (iter1, sum1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonces]: loop 2:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.impl.nonces_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (p : Std.Usize) (u : Std.Usize) (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => packed.Packed.impl.nonces_loop1_loop0.body i s p u
      iter1 sum1)
    (iter, sum)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonces]: loop body 1:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.impl.nonces_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (a : Array Std.Usize 2#usize)
  (a1 : Array Std.Usize 3#usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (c : coins.Coins)
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : relations.Relations)
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.Fq) (o : prepare.Outputs)
  (e : extension.Ext moulin_core.field.Fp 8#usize)
  (v1 : alloc.vec.Vec packed.verify.Part)
  (v2 : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
  (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize))
  (s10 : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s11 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a2 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (w : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done w)
  | some p =>
    let u ← p / i2
    let sum ←
      packed.Packed.impl.nonces_loop1_loop0
        { start := 0#usize, «end» := moulin_core.hadamard.PALEY } i2 s6 p u
        moulin_core.field.Fp.ZERO
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s5
    let i10 ←
      packed.Packed.in_block
        {
          l :=
            {
              k := i,
              d := i1,
              c := i2,
              groups := i3,
              b := i4,
              width := i5,
              roots := i6,
              mixing := i7,
              tied := i8,
              candidates := i9,
              pieces := a,
              counts := a1
            },
          work := w,
          given := s,
          kept := s1,
          kept_q := s2,
          given_kept := s3,
          covers := s4,
          sums := s5,
          mixed := s6,
          coins := c,
          nonces := s7,
          tied := s8,
          second := r,
          correlations := s9,
          images := v,
          outputs := o,
          sigma := e,
          parts := v1,
          folded := v2,
          z := s10,
          h := s11,
          fits := a2
        } 3#usize 2#usize p
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 i10
    let r1 ← relations.Relations.product w.relations f sum
    let r2 ←
      relations.Relations.close r1 moulin_core.field.Fp.ZERO
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, { w with relations := r2 }))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonces]: loop 1:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.impl.nonces_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 3#usize) (w : coins.Work)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (c : coins.Coins)
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : relations.Relations)
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.Fq) (o : prepare.Outputs)
  (e : extension.Ext moulin_core.field.Fp 8#usize)
  (v1 : alloc.vec.Vec packed.verify.Part)
  (v2 : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
  (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize))
  (s10 : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s11 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a2 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize) :
  Result coins.Work
  := do
  loop
    (fun (iter1, w1) => packed.Packed.impl.nonces_loop1.body i i1 i2 i3 i4 i5
      i6 i7 i8 i9 a a1 s s1 s2 s3 s4 s5 s6 c s7 s8 r s9 v o e v1 v2 s10 s11 a2
      iter1 w1)
    (iter, w)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::nonces]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.impl.nonces
  (self : packed.Packed) (given : Slice moulin_core.field.Fp) :
  Result packed.Packed
  := do
  let (w, s) ←
    packed.Packed.impl.nonces_loop0 { start := 0#usize, «end» := self.l.b }
      self.l.k self.l.d self.l.c self.l.groups self.l.b self.l.width
      self.l.roots self.l.mixing self.l.tied self.l.candidates self.l.pieces
      self.l.counts self.work self.mixed given
  let w1 ←
    packed.Packed.impl.nonces_loop1 { start := 0#usize, «end» := self.l.b }
      self.l.k self.l.d self.l.c self.l.groups self.l.b self.l.width
      self.l.roots self.l.mixing self.l.tied self.l.candidates self.l.pieces
      self.l.counts w self.given self.kept self.kept_q self.given_kept
      self.covers self.sums s self.coins self.nonces self.tied self.second
      self.correlations self.images self.outputs self.sigma self.parts
      self.folded self.z self.h self.fits
  let s1 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  ok { self with work := w1, sums := s1, mixed := s }

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::sign]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.sign
  (self : packed.Packed) (w : moulin_core.field.Fp) (n : Std.Usize) :
  Result packed.Packed
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.work.plain
  let i ← packed.layout.Layout.rest self.l false
  let i1 ← i + n
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v i1
  let f ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul w a
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.given
  let i2 ← self.l.roots + n
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v1 i2
  let r ← relations.Relations.product self.work.relations f f1
  ok { self with work := { self.work with relations := r } }

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::signs]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.signs_loop.body
  (w : Array Std.I64 14#usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : packed.Packed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.Packed)
    packed.Packed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some e =>
    let i ← Array.index_usize w e
    let f ← moulin_core.field.Fp.from_i64 i
    let f1 ← engine.HALF
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f
    let i1 ← plain.RUNS
    let i2 ← packed.Packed.in_block self i1 e p
    let self1 ← packed.Packed.sign self f2 i2
    ok (cont (iter1, self1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::signs]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.signs_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.Packed)
  (w : Array Std.I64 14#usize) (p : Std.Usize) :
  Result packed.Packed
  := do
  loop
    (fun (iter1, self1) => packed.Packed.signs_loop.body w p iter1 self1)
    (iter, self)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::signs]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[reducible]
def _root_.moulin_majority.packed.Packed.signs
  (self : packed.Packed) (w : Array Std.I64 14#usize) (p : Std.Usize) :
  Result packed.Packed
  := do
  packed.Packed.signs_loop
    { start := 0#usize, «end» := moulin_core.dist.SIGNS } self w p

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::unmixed]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.unmixed_loop.body
  (iter : core.ops.range.Range Std.Usize) (l : packed.layout.Layout)
  (w : coins.Work)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (c : coins.Coins)
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : relations.Relations)
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.Fq) (o : prepare.Outputs)
  (e : extension.Ext moulin_core.field.Fp 8#usize)
  (v1 : alloc.vec.Vec packed.verify.Part)
  (v2 : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
  (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize))
  (s10 : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s11 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.layout.Layout
    × coins.Work × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × coins.Coins × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × relations.Relations ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec moulin_core.field.Fq) × prepare.Outputs × (extension.Ext
    moulin_core.field.Fp 8#usize) × (alloc.vec.Vec packed.verify.Part) ×
    (alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize)) ×
    (moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
    8#usize) 1#usize)) × (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) × (Array
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize))
    (packed.layout.Layout × coins.Work × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fq)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × coins.Coins ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    relations.Relations × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fq) ×
    prepare.Outputs × (extension.Ext moulin_core.field.Fp 8#usize) ×
    (alloc.vec.Vec packed.verify.Part) × (alloc.vec.Vec (Array
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) 2#usize)) × (moulin_core.secret.Secret
    (Array (extension.Ext moulin_core.field.Fp 8#usize) 1#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) × (Array (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U8)) 2#usize)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none =>
    ok (done (l, w, s, s1, s2, s3, s4, s5, s6, c, s7, s8, r, s9, v, o, e, v1,
      v2, s10, s11, a))
  | some p =>
    let self ←
      packed.Packed.signs
        {
          l,
          work := w,
          given := s,
          kept := s1,
          kept_q := s2,
          given_kept := s3,
          covers := s4,
          sums := s5,
          mixed := s6,
          coins := c,
          nonces := s7,
          tied := s8,
          second := r,
          correlations := s9,
          images := v,
          outputs := o,
          sigma := e,
          parts := v1,
          folded := v2,
          z := s10,
          h := s11,
          fits := a
        } moulin_core.dist.M p
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.sums
    let i ← packed.Packed.in_block self 3#usize 0#usize p
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 i
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.sums
    let i1 ← packed.Packed.in_block self 3#usize 1#usize p
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v4 i1
    let r1 ← relations.Relations.product self.work.relations f f1
    let r2 ←
      relations.Relations.close r1 moulin_core.field.Fp.ZERO
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, self.l, { self.work with relations := r2 }, self.given,
      self.kept, self.kept_q, self.given_kept, self.covers, self.sums,
      self.mixed, self.coins, self.nonces, self.tied, self.second,
      self.correlations, self.images, self.outputs, self.sigma, self.parts,
      self.folded, self.z, self.h, self.fits))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::unmixed]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.unmixed_loop
  (iter : core.ops.range.Range Std.Usize) (l : packed.layout.Layout)
  (w : coins.Work)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (c : coins.Coins)
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : relations.Relations)
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.Fq) (o : prepare.Outputs)
  (e : extension.Ext moulin_core.field.Fp 8#usize)
  (v1 : alloc.vec.Vec packed.verify.Part)
  (v2 : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
  (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize))
  (s10 : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s11 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize) :
  Result (packed.layout.Layout × coins.Work × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fq)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × coins.Coins ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    relations.Relations × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fq) ×
    prepare.Outputs × (extension.Ext moulin_core.field.Fp 8#usize) ×
    (alloc.vec.Vec packed.verify.Part) × (alloc.vec.Vec (Array
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) 2#usize)) × (moulin_core.secret.Secret
    (Array (extension.Ext moulin_core.field.Fp 8#usize) 1#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) × (Array (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U8)) 2#usize))
  := do
  loop
    (fun (iter1, l1, w1, s12, s13, s14, s15, s16, s17, s18, c1, s19, s20, r1,
      s21, v3, o1, e1, v4, v5, s22, s23, a1) => packed.Packed.unmixed_loop.body
      iter1 l1 w1 s12 s13 s14 s15 s16 s17 s18 c1 s19 s20 r1 s21 v3 o1 e1 v4 v5
      s22 s23 a1)
    (iter, l, w, s, s1, s2, s3, s4, s5, s6, c, s7, s8, r, s9, v, o, e, v1, v2,
      s10, s11, a)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::unmixed]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.unmixed
  (self : packed.Packed) (out : Slice moulin_core.field.Fp) :
  Result packed.Packed
  := do
  let i ← 3#usize * self.l.b
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) out { «end» := i }
  let v ← alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← 3#usize * self.l.b
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp) out
      { start := i1 }
  let v1 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s2
  let s3 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let c ← coins.Coins.new s3
  let (l, w, s4, s5, s6, s7, s8, s9, s10, c1, s11, s12, r, s13, v2, o, e, v3,
    v4, s14, s15, a) ←
    packed.Packed.unmixed_loop { start := 0#usize, «end» := self.l.b } 
      self.l self.work self.given self.kept self.kept_q self.given_kept
      self.covers s1 self.mixed c self.nonces self.tied self.second
      self.correlations self.images self.outputs self.sigma self.parts
      self.folded self.z self.h self.fits
  ok
    {
      l,
      work := w,
      given := s4,
      kept := s5,
      kept_q := s6,
      given_kept := s7,
      covers := s8,
      sums := s9,
      mixed := s10,
      coins := c1,
      nonces := s11,
      tied := s12,
      second := r,
      correlations := s13,
      images := v2,
      outputs := o,
      sigma := e,
      parts := v3,
      folded := v4,
      z := s14,
      h := s15,
      fits := a
    }

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::gift]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.gift
  (self : packed.Packed) (ch : channel.Channel) (landed : wire.Landed)
  (n : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    packed.Packed)
  := do
  let i ← packed.layout.Layout.gives self.l n 0#usize
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let points ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ←
    packed.take moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch 
      self.l landed n 0#usize s
  let v2 := deref_mut_back1 s1
  let points1 := deref_mut_back v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points1
  let s2 := alloc.vec.Vec.deref v3
  let s3 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.given s2
  ok (points1, { self with given := s3 })

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::relations]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.relations
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed)
  (n : Std.Usize) :
  Result packed.Packed
  := do
  let i ← n - 1#usize
  let (given, self1) ← packed.Packed.gift self e.ch landed i
  let i1 ← n - 1#usize
  let lead ← packed.layout.Layout.ahead self1.l i1
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO lead
  let back ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) given
  if n = 6#usize
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v1 { start := lead }
    let back1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes back s
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) back1
    let s1 := alloc.vec.Vec.deref v2
    let (out, r) ← relations.Relations.land self1.work.relations s1
    let self2 ←
      if n = 5#usize
      then
        do
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
        let s2 := alloc.vec.Vec.deref v3
        packed.Packed.unmixed
          { self1 with work := { self1.work with relations := r } } s2
      else
        do
        let i2 ← n - 6#usize
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            moulin_core.field.Fp) v3 { start := lead }
        let c ← coins.Coins.land self1.coins i2 s2
        ok
          { self1 with work := { self1.work with relations := r }, coins := c }
    let self3 ←
      if n = 6#usize
      then
        do
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) given
        let s2 := alloc.vec.Vec.deref v3
        packed.Packed.impl.nonces self2 s2
      else
        if n = 7#usize
        then
          do
          let b ← packed.Packed.holds self2
          if b
          then packed.Packed.correlate self2 e landed
          else
            if n = 8#usize
            then
              let b1 ← packed.Packed.holds self2
              if b1
              then
                let v3 ←
                  wire.Landed.values
                    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
                    0#usize 0#usize
                let s2 := alloc.vec.Vec.deref v3
                let (s3, r1) ← relations.Relations.land self2.second s2
                ok { self2 with second := r1, correlations := s3 }
              else ok self2
            else ok self2
        else
          if n = 8#usize
          then
            do
            let b ← packed.Packed.holds self2
            if b
            then
              let v3 ←
                wire.Landed.values
                  moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
                  0#usize 0#usize
              let s2 := alloc.vec.Vec.deref v3
              let (s3, r1) ← relations.Relations.land self2.second s2
              ok { self2 with second := r1, correlations := s3 }
            else ok self2
          else ok self2
    if n < 11#usize
    then
      let i2 ← n - 5#usize
      let w ← coins.Coins.open self3.coins i2 self3.work
      ok { self3 with work := w }
    else packed.Packed.results self3
  else
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v1 { start := 0#usize }
    let back1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes back s
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) back1
    let s1 := alloc.vec.Vec.deref v2
    let (out, r) ← relations.Relations.land self1.work.relations s1
    let self2 ←
      if n = 5#usize
      then
        do
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
        let s2 := alloc.vec.Vec.deref v3
        packed.Packed.unmixed
          { self1 with work := { self1.work with relations := r } } s2
      else
        do
        let i2 ← n - 6#usize
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            moulin_core.field.Fp) v3 { start := lead }
        let c ← coins.Coins.land self1.coins i2 s2
        ok
          { self1 with work := { self1.work with relations := r }, coins := c }
    let self3 ←
      if n = 6#usize
      then
        do
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) given
        let s2 := alloc.vec.Vec.deref v3
        packed.Packed.impl.nonces self2 s2
      else
        if n = 7#usize
        then
          do
          let b ← packed.Packed.holds self2
          if b
          then packed.Packed.correlate self2 e landed
          else
            if n = 8#usize
            then
              let b1 ← packed.Packed.holds self2
              if b1
              then
                let v3 ←
                  wire.Landed.values
                    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
                    0#usize 0#usize
                let s2 := alloc.vec.Vec.deref v3
                let (s3, r1) ← relations.Relations.land self2.second s2
                ok { self2 with second := r1, correlations := s3 }
              else ok self2
            else ok self2
        else
          if n = 8#usize
          then
            do
            let b ← packed.Packed.holds self2
            if b
            then
              let v3 ←
                wire.Landed.values
                  moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
                  0#usize 0#usize
              let s2 := alloc.vec.Vec.deref v3
              let (s3, r1) ← relations.Relations.land self2.second s2
              ok { self2 with second := r1, correlations := s3 }
            else ok self2
          else ok self2
    if n < 11#usize
    then
      let i2 ← n - 5#usize
      let w ← coins.Coins.open self3.coins i2 self3.work
      ok { self3 with work := w }
    else packed.Packed.results self3

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::show]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.show_loop.body
  (l : packed.layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (e : prepare.Early) (n : Std.Usize) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (points : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (prepare.Early × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, points))
  | some j =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref e.audit.live
    let i ← packed.layout.Layout.cover_of l s1 n start j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 j
    let v3 := index_mut_back f2
    let points1 := deref_mut_back v3
    ok (cont (iter1, points1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::show]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.show_loop
  (iter : core.ops.range.Range Std.Usize) (l : packed.layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (e : prepare.Early) (n : Std.Usize)
  (points : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (start : Std.Usize) :
  Result (prepare.Early × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, points1) => packed.Packed.show_loop.body l s e n start iter1
      points1)
    (iter, points)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::show]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.show
  (self : packed.Packed) (e : prepare.Early) (n : Std.Usize)
  (points : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let start ← packed.layout.Layout.start self.l n
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points
  let i := alloc.vec.Vec.len v
  let (e1, points1) ←
    packed.Packed.show_loop { start := 0#usize, «end» := i } self.l self.covers
      e n points start
  let f ← packed.layout.Layout.field self.l e1.ch.group n
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points1
  let s := alloc.vec.Vec.deref v1
  let s1 ← channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  channel.single f s1

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::program]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.program
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × packed.Packed)
  := do
  let b ← channel.Channel.is_party e.ch
  let self1 ←
    if b
    then packed.Packed.relations self e landed e.ch.round
    else ok self
  let (waiting, r) ← relations.Relations.impl.waiting self1.work.relations
  let (fields, entries) ←
    packed.Packed.show
      { self1 with work := { self1.work with relations := r } } e e.ch.round
      waiting
  if e.ch.round = 7#usize
  then
    let (s, r1) ← relations.Relations.impl.waiting self1.second
    let i ← moulin_core.ntt.N * e.task.attempts
    let (first, sums) ← engine.Engine.summed e.ch s i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields 0#usize
    let f1 ← wire.Field.Insts.CoreCloneClone.clone f
    let first1 ← alloc.vec.Vec.push first f1
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
    let i1 ← moulin_core.fips.LEN_K
    let i2 ← i1 * e.task.attempts
    let v ← moulin_core.pack.Vector.values_q i2
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let f2 ← wire.Field.plain e.ch.group wire.Route.Word s1 s2
    let first2 ← alloc.vec.Vec.push first1 f2
    let (s3, _) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) entries 0#usize
    let (s4, _) ←
      core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
        (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes)) s3
    let sums1 ← alloc.vec.Vec.push sums s4
    let s5 ← channel.empty
    let sums2 ← alloc.vec.Vec.push sums1 s5
    ok ((first2, sums2),
      { self1 with work := { self1.work with relations := r }, second := r1 })
  else
    if e.ch.round = 8#usize
    then
      let v ←
        wire.Landed.values moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
          landed 2#usize 0#usize
      ok ((fields, entries),
        { self1 with work := { self1.work with relations := r }, images := v })
    else
      if e.ch.round = 11#usize
      then
        let s ← lift (Array.to_slice (Std.Array.empty Std.Usize))
        let i ← packed.layout.Layout.shown self1.l 11#usize
        let i1 ← self1.l.k * i
        let v ← moulin_core.pack.Vector.values i1
        let s1 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        let f ← wire.Field.plain e.ch.group wire.Route.Word s s1
        let fields1 ← alloc.vec.Vec.push fields f
        let s2 ←
          lift (Array.to_slice
            (Array.make 4#usize [ 104#u8, 101#u8, 108#u8, 100#u8 ]))
        let s3 ←
          lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
        let f1 ← wire.Field.echo e.ch.group s2 s3
        let fields2 ← alloc.vec.Vec.push fields1 f1
        let s4 ← channel.empty
        let entries1 ← alloc.vec.Vec.push entries s4
        let s5 ← channel.empty
        let entries2 ← alloc.vec.Vec.push entries1 s5
        ok ((fields2, entries2),
          { self1 with work := { self1.work with relations := r } })
      else
        ok ((fields, entries),
          { self1 with work := { self1.work with relations := r } })

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::sum]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.sum_loop.body
  (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : packed.Packed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.Packed)
    packed.Packed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some e =>
    let i ← plain.RUNS
    let i1 ← packed.Packed.in_block self i e p
    let f ← engine.HALF
    let self1 ← packed.Packed.sign self f i1
    ok (cont (iter1, self1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::sum]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.sum_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.Packed)
  (p : Std.Usize) :
  Result packed.Packed
  := do
  loop
    (fun (iter1, self1) => packed.Packed.sum_loop.body p iter1 self1)
    (iter, self)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::sum]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.sum
  (self : packed.Packed) (j : Std.Usize) : Result packed.Packed := do
  let block ← moulin_core.hadamard.PALEY * self.l.c
  let i ← j / block
  let kind ← i % 3#usize
  let i1 ← j / block
  let i2 ← i1 / 3#usize
  let i3 ← block * i2
  let i4 ← j % block
  let p ← i3 + i4
  let i5 ← 3#usize * self.l.b
  if j >= i5
  then
    let i6 ← 19#usize * self.l.b
    let i7 ← i6 + j
    let f ← engine.HALF
    let self1 ← packed.Packed.sign self f i7
    let f1 ← engine.HALF
    let w ← coins.Work.masked self1.work f1
    ok { self1 with work := w }
  else
    if kind = 0#usize
    then
      let self1 ← packed.Packed.signs self moulin_core.dist.V p
      let w ← coins.Work.masked self1.work moulin_core.field.Fp.ZERO
      ok { self1 with work := w }
    else
      if kind = 1#usize
      then
        let i6 ← moulin_core.dist.SIGNS + moulin_core.dist.BITS
        let self1 ←
          packed.Packed.sum_loop
            { start := moulin_core.dist.SIGNS, «end» := i6 } self p
        let i7 ← lift (UScalar.hcast .I64 moulin_core.dist.BITS)
        let f ← moulin_core.field.Fp.from_i64 i7
        let f1 ← engine.HALF
        let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f
        let w ← coins.Work.masked self1.work f2
        ok { self1 with work := w }
      else
        let i6 ← plain.RUNS
        let i7 ← i6 - 1#usize
        let i8 ← plain.RUNS
        let i9 ← packed.Packed.in_block self i8 i7 p
        let self1 ← packed.Packed.sign self moulin_core.field.Fp.ONE i9
        let w ← coins.Work.masked self1.work moulin_core.field.Fp.ZERO
        ok { self1 with work := w }

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::roots]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.roots_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (a : Array Std.Usize 2#usize)
  (a1 : Array Std.Usize 3#usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (relations1 : relations.Relations) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relations.Relations)
    relations.Relations)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done relations1)
  | some n =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i10 ←
      packed.layout.Layout.rest
        {
          k := i,
          d := i1,
          c := i2,
          groups := i3,
          b := i4,
          width := i5,
          roots := i6,
          mixing := i7,
          tied := i8,
          candidates := i9,
          pieces := a,
          counts := a1
        } false
    let i11 ← i10 + n
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i11
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 n
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub a2 b
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add a2 b
    let relations2 ← relations.Relations.product relations1 f f1
    let relations3 ←
      relations.Relations.close relations2 moulin_core.field.Fp.ZERO
        moulin_core.field.Fp.ZERO
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let i12 ← i6 + n
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i12
    let relations4 ← relations.Relations.product relations3 f2 b
    let f3 ←
      moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
    let relations5 ←
      relations.Relations.close relations4 f3 moulin_core.field.Fp.ZERO
    ok (cont (iter1, relations5))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::roots]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.roots_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 3#usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (relations1 : relations.Relations) :
  Result relations.Relations
  := do
  loop
    (fun (iter1, relations2) => packed.Packed.roots_loop.body i i1 i2 i3 i4 i5
      i6 i7 i8 i9 a a1 s s1 iter1 relations2)
    (iter, relations1)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::roots]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.roots (self : packed.Packed) : Result packed.Packed := do
  let i ← Array.index_usize self.l.pieces 0#usize
  let i1 ← Array.index_usize self.l.pieces 1#usize
  let i2 ← i * i1
  let relations1 ← relations.Relations.with_room i2
  let relations2 ←
    packed.Packed.roots_loop { start := 0#usize, «end» := self.l.roots }
      self.l.k self.l.d self.l.c self.l.groups self.l.b self.l.width
      self.l.roots self.l.mixing self.l.tied self.l.candidates self.l.pieces
      self.l.counts self.work.plain self.given relations1
  let (_, relations3) ← relations.Relations.impl.waiting relations2
  let i3 ← 2#usize * self.l.roots
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i3
  let s := alloc.vec.Vec.deref v
  let (_, relations4) ← relations.Relations.land relations3 s
  let i4 ← packed.layout.Layout.rest self.l false
  let i5 ← i4 + self.l.roots
  ok
    { self with work := { self.work with next := i5, relations := relations4 }
    }

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::candidates]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.candidates_loop.body
  (self : packed.Packed) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← n / moulin_core.dist.COORDINATES
    let i1 ← n % moulin_core.dist.COORDINATES
    let a ← packed.layout.Layout.coordinate self.l i i1
    let p ← Array.index_usize a 0#usize
    let s ← Array.index_usize a 1#usize
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.kept
    let i2 ← packed.layout.Layout.tie_at self.l p s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i2
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f
    ok (cont (iter1, out1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::candidates]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.candidates_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.Packed)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => packed.Packed.candidates_loop.body self iter1 out1)
    (iter, out)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::candidates]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.candidates
  (self : packed.Packed) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let out ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let b ← packed.Packed.holds self
  let (self1, i) ←
    if b
    then
      do
      let i1 ← moulin_core.dist.COORDINATES * self.l.candidates
      ok (self, i1)
    else ok (self, 0#usize)
  packed.Packed.candidates_loop { start := 0#usize, «end» := i } self1 out

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::fourth]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.fourth_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : packed.Packed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.Packed)
    packed.Packed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j => let self1 ← packed.Packed.sum self j
              ok (cont (iter1, self1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::fourth]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.fourth_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.Packed) :
  Result packed.Packed
  := do
  loop
    (fun (iter1, self1) => packed.Packed.fourth_loop.body iter1 self1)
    (iter, self)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::fourth]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.fourth
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × packed.Packed)
  := do
  let b ← channel.Channel.is_party e.ch
  if b
  then
    let (_, self1) ← packed.Packed.gift self e.ch landed 3#usize
    let self2 ← packed.Packed.roots self1
    let i ← packed.layout.Layout.zeroed self2.l 4#usize
    let self3 ←
      packed.Packed.fourth_loop { start := 0#usize, «end» := i } self2
    let (waiting, r) ← relations.Relations.impl.waiting self3.work.relations
    let message ←
      packed.Packed.show
        { self3 with work := { self3.work with relations := r } } e 4#usize
        waiting
    let b1 ←
      packed.Packed.holds
        { self3 with work := { self3.work with relations := r } }
    let (l, count) ←
      if b1
      then
        do
        let i1 ← moulin_core.dist.COORDINATES * self3.l.candidates
        ok (self3.l, i1)
      else ok (self3.l, 0#usize)
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) e.seeds
    let s := alloc.vec.Vec.deref v
    let s1 ←
      packed.Packed.candidates
        { self3 with l, work := { self3.work with relations := r } }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self3.kept_q
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fq) v2 { «end» := count }
    let message1 ← rounding.Audit.answer e.audit e.ch e.params s s2 s3 message
    ok (message1, { self3 with l, work := { self3.work with relations := r } })
  else
    let (waiting, r) ← relations.Relations.impl.waiting self.work.relations
    let message ←
      packed.Packed.show
        { self with work := { self.work with relations := r } } e 4#usize
        waiting
    let b1 ←
      packed.Packed.holds
        { self with work := { self.work with relations := r } }
    let (l, count) ←
      if b1
      then
        do
        let i ← moulin_core.dist.COORDINATES * self.l.candidates
        ok (self.l, i)
      else ok (self.l, 0#usize)
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) e.seeds
    let s := alloc.vec.Vec.deref v
    let s1 ←
      packed.Packed.candidates
        { self with l, work := { self.work with relations := r } }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.kept_q
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fq) v2 { «end» := count }
    let message1 ← rounding.Audit.answer e.audit e.ch e.params s s2 s3 message
    ok (message1, { self with l, work := { self.work with relations := r } })

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::third]: loop body 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.Packed.third_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (squares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares)
  | some n =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v n
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 n
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let squares1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes squares f2
    ok (cont (iter1, squares1))

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::third]: loop 0:
    Source: 'moulin/majority/src/packed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.Packed.third_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (squares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, squares1) => packed.Packed.third_loop.body s iter1 squares1)
    (iter, squares)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::third]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.third
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × packed.Packed)
  := do
  let squares ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let b ← channel.Channel.is_party e.ch
  if b
  then
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.work.plain
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ←
      packed.take moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e.ch 
        self.l landed 2#usize 0#usize s
    let (v1, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.kept
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v1)
    let s3 ←
      packed.take moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e.ch 
        self.l landed 2#usize 1#usize s2
    let (v2, deref_mut_back4) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.kept_q
    let (s4, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v2)
    let s5 ←
      packed.take moulin_core.field.Fq.Insts.Moulin_coreFieldScalar e.ch 
        self.l landed 2#usize 2#usize s4
    let i ← packed.layout.Layout.rest self.l false
    let i1 ← packed.layout.Layout.rest self.l false
    let i2 ← i1 + self.l.roots
    let v3 := deref_mut_back5 s5
    let s6 := deref_mut_back4 v3
    let v4 := deref_mut_back3 s3
    let s7 := deref_mut_back2 v4
    let v5 := deref_mut_back1 s1
    let s8 := deref_mut_back v5
    let squares1 ←
      packed.Packed.third_loop { start := i, «end» := i2 } s8 squares
    let (fields, entries) ←
      packed.Packed.show
        {
          self
            with
            work := { self.work with plain := s8 }, kept := s7, kept_q := s6
        } e 3#usize squares1
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) e.seeds
    let s9 := alloc.vec.Vec.deref v6
    let s10 ←
      packed.Packed.candidates
        {
          self
            with
            work := { self.work with plain := s8 }, kept := s7, kept_q := s6
        }
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s10
    let s11 := alloc.vec.Vec.deref v7
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s6
    let s12 := alloc.vec.Vec.deref v8
    let (field, told) ←
      rounding.Dithers.round e.dithers e.ch e.params s9 s11 s12
        self.l.candidates
    let s13 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 100#u8, 101#u8, 97#u8, 108#u8, 116#u8 ]))
    let v9 ← group.Group.olds e.ch.group
    let s14 := alloc.vec.Vec.deref v9
    let s15 := alloc.vec.Vec.deref e.ch.group.holders
    let s16 ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
    let f ← wire.Field.new e.ch.group wire.Route.Echo s13 s14 s15 s16
    let fields1 ← alloc.vec.Vec.push fields f
    let fields2 ← alloc.vec.Vec.push fields1 field
    let s17 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
    let v10 ← moulin_core.pack.Vector.bytes 64#usize
    let s18 ← lift (Array.to_slice (Array.make 1#usize [ v10 ]))
    let f1 ← wire.Field.plain e.ch.group wire.Route.Word s17 s18
    let fields3 ← alloc.vec.Vec.push fields2 f1
    let s19 ← channel.empty
    let entries1 ← alloc.vec.Vec.push entries s19
    let entries2 ← alloc.vec.Vec.push entries1 told
    let s20 ← channel.empty
    let entries3 ← alloc.vec.Vec.push entries2 s20
    ok ((fields3, entries3),
      {
        self
          with
          work := { self.work with plain := s8 }, kept := s7, kept_q := s6
      })
  else
    let (fields, entries) ← packed.Packed.show self e 3#usize squares
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) e.seeds
    let s := alloc.vec.Vec.deref v
    let s1 ← packed.Packed.candidates self
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.kept_q
    let s3 := alloc.vec.Vec.deref v2
    let (field, told) ←
      rounding.Dithers.round e.dithers e.ch e.params s s2 s3 self.l.candidates
    let s4 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 100#u8, 101#u8, 97#u8, 108#u8, 116#u8 ]))
    let v3 ← group.Group.olds e.ch.group
    let s5 := alloc.vec.Vec.deref v3
    let s6 := alloc.vec.Vec.deref e.ch.group.holders
    let s7 ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
    let f ← wire.Field.new e.ch.group wire.Route.Echo s4 s5 s6 s7
    let fields1 ← alloc.vec.Vec.push fields f
    let fields2 ← alloc.vec.Vec.push fields1 field
    let s8 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
    let v4 ← moulin_core.pack.Vector.bytes 64#usize
    let s9 ← lift (Array.to_slice (Array.make 1#usize [ v4 ]))
    let f1 ← wire.Field.plain e.ch.group wire.Route.Word s8 s9
    let fields3 ← alloc.vec.Vec.push fields2 f1
    let s10 ← channel.empty
    let entries1 ← alloc.vec.Vec.push entries s10
    let entries2 ← alloc.vec.Vec.push entries1 told
    let s11 ← channel.empty
    let entries3 ← alloc.vec.Vec.push entries2 s11
    ok ((fields3, entries3), self)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::deal]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.deal
  (self : packed.Packed) (ch : channel.Channel) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × packed.Packed)
  := do
  let told ← channel.empty
  let b ← channel.Channel.is_party ch
  let (self1, told1) ←
    if b
    then
      do
      let (entry, plain1, covers, (kept, kept_q)) ←
        packed.dealing.send ch self.l
      ok
        ({
           self
             with
             work := { self.work with plain := plain1 }, kept, kept_q, covers
         }, entry)
    else ok (self, told)
  let f ← packed.layout.Layout.field self1.l ch.group 2#usize
  let p ← channel.single f told1
  ok (p, self1)

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::new]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.new (task : committee.Task) : Result packed.Packed := do
  let l ← packed.layout.Layout.of task
  let w ← coins.Work.Insts.CoreDefaultDefault.default
  let s ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s1 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s2 ← packed.none moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes
  let s3 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s4 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s5 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s6 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let c ← coins.Coins.Insts.CoreDefaultDefault.default
  let s7 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s8 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let r ← relations.Relations.Insts.CoreDefaultDefault.default
  let s9 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let o ← prepare.Outputs.Insts.CoreDefaultDefault.default
  let e ←
    extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let s10 ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize
      (zeroize.Zeroize.Blanket (extension.Ext.Insts.ZeroizeDefaultIsZeroes
      8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)))
      (Array.make 1#usize [ e ])
  let s11 ←
    packed.none (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)
  let s12 ← channel.empty
  let s13 ← channel.empty
  let e1 ←
    extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  ok
    {
      l,
      work := w,
      given := s,
      kept := s1,
      kept_q := s2,
      given_kept := s3,
      covers := s4,
      sums := s5,
      mixed := s6,
      coins := c,
      nonces := s7,
      tied := s8,
      second := r,
      correlations := s9,
      images := (alloc.vec.Vec.new moulin_core.field.Fq),
      outputs := o,
      sigma := e1,
      parts := (alloc.vec.Vec.new packed.verify.Part),
      folded :=
        (alloc.vec.Vec.new
          (Array
          (moulin_core.secret.Secret
          (alloc.vec.Vec
          (extension.Ext
          moulin_core.field.Fp
          8#usize)))
          2#usize)),
      z := s10,
      h := s11,
      fits := (Array.make 2#usize [ s12, s13 ])
    }

end moulin_majority
