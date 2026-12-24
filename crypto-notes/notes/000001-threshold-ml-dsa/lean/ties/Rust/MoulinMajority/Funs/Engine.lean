-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.AllocSrcVecMod
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Coins
import Rust.MoulinMajority.Funs.Deal
import Rust.MoulinMajority.Funs.Extension
import Rust.MoulinMajority.Funs.Fold
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.Open
import Rust.MoulinMajority.Funs.Relations
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.Wire
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::unmasked]: loop body 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.engine.Engine.unmasked_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (first : Std.Usize) (opened : Slice moulin_core.field.Fp)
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
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i ← first + k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let f1 ← Slice.index_usize opened k
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f2
    ok (cont (iter1, out1))

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::unmasked]: loop 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop]
def _root_.moulin_majority.engine.Engine.unmasked_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (first : Std.Usize) (opened : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => engine.Engine.unmasked_loop.body s first opened iter1
      out1)
    (iter, out)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::unmasked]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.unmasked
  (self : engine.Engine) (first : Std.Usize)
  (opened : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len opened
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let (s, _) := self.kept
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let b ← alloc.vec.Vec.is_empty Global v1
  let i1 ← if b
           then ok 0#usize
           else ok (Slice.len opened)
  engine.Engine.unmasked_loop { start := 0#usize, «end» := i1 } s first opened
    out

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::deals_in]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.deals_in (self : engine.Engine) : Result Bool := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.work.plain
  let b ← alloc.vec.Vec.is_empty Global v
  ok (¬ b)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::land]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.land
  (self : engine.Engine) (opened : Slice moulin_core.field.Fp) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    engine.Engine)
  := do
  let b ← engine.Engine.deals_in self
  if b
  then
    let (s, r) ← relations.Relations.land self.work.relations opened
    ok (s, { self with work := { self.work with relations := r } })
  else
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fp)
    ok (s, self)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::tie]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.tie
  (self : engine.Engine) (v : moulin_core.field.Fp) :
  Result engine.Engine
  := do
  let (s, _) := self.kept
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v1 self.next_kept
  let r ← relations.Relations.close self.work.relations v f
  let i ← self.next_kept + 1#usize
  ok { self with work := { self.work with relations := r }, next_kept := i }

/-- [moulin_majority::engine::HALF]
    Source: 'moulin/majority/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.engine.HALF : Result moulin_core.field.Fp := do
  let i ← moulin_core.field.P
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← i1 + 1#i64
  let i3 ← i2 / 2#i64
  moulin_core.field.Fp.from_i64 i3

/-- [moulin_majority::engine::pad]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.pad
  (ch : channel.Channel) (dealers : Slice Std.Usize)
  (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let b ← channel.Channel.among ch dealers
  if b
  then
    channel.Channel.pad moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch
      suite.OPEN_PAD ch.round dealers values
  else ok values

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::summed]: loop body 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.engine.Engine.summed_loop.body
  (weight : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v k
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f weight
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 k
    let v2 := index_mut_back f1
    let values1 := deref_mut_back v2
    ok (cont (iter1, values1))

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::summed]: loop 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop]
def _root_.moulin_majority.engine.Engine.summed_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (weight : moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, values1) => engine.Engine.summed_loop.body weight iter1
      values1)
    (iter, values)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::summed]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.summed
  (ch : channel.Channel)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (count : Std.Usize) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let dealers ← group.Group.dealers ch.group
  let s := alloc.vec.Vec.deref dealers
  let weight ←
    group.Group.weight moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      ch.group s ch.me
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
  let i := alloc.vec.Vec.len v
  let values1 ←
    engine.Engine.summed_loop { start := 0#usize, «end» := i } values weight
  let s1 := alloc.vec.Vec.deref dealers
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ← engine.pad ch s1 s2
  let s4 := alloc.vec.Vec.deref dealers
  let v2 ← moulin_core.pack.Vector.values count
  let s5 ← lift (Array.to_slice (Array.make 1#usize [ v2 ]))
  let f ← wire.Field.plain ch.group wire.Route.Sum s4 s5
  let v3 := deref_mut_back1 s3
  let values2 := deref_mut_back v3
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values2
  let s6 := alloc.vec.Vec.deref v4
  let s7 ← channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s6
  channel.single f s7

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::open]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.open
  (self : engine.Engine) (ch : channel.Channel) (count : Std.Usize) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × engine.Engine)
  := do
  let (s, r) ← relations.Relations.impl.waiting self.work.relations
  let p ← engine.Engine.summed ch s count
  ok (p, { self with work := { self.work with relations := r } })

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::signs]: loop body 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.engine.Engine.signs_loop0.body
  (roots : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (squared : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squared)
  | some n =>
    if squared
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) roots n
      let squared1 ←
        core.cmp.PartialEq.ne.trait_default
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
          moulin_core.field.Fp.ZERO
      ok (cont (iter1, squared1))
    else ok (cont (iter1, false))

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::signs]: loop 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop]
def _root_.moulin_majority.engine.Engine.signs_loop0
  (iter : core.ops.range.Range Std.Usize)
  (roots : alloc.vec.Vec moulin_core.field.Fp) (squared : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, squared1) => engine.Engine.signs_loop0.body roots iter1
      squared1)
    (iter, squared)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::signs]: loop body 1:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.engine.Engine.signs_loop1.body
  (self : engine.Engine) (roots : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (signs : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (engine.Engine × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, signs))
  | some n =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.work.plain
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v n
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) roots n
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) signs
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 n
    let v2 := index_mut_back f2
    let signs1 := deref_mut_back v2
    ok (cont (iter1, signs1))

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::signs]: loop 1:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop]
def _root_.moulin_majority.engine.Engine.signs_loop1
  (iter : core.ops.range.Range Std.Usize) (self : engine.Engine)
  (roots : alloc.vec.Vec moulin_core.field.Fp)
  (signs : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (engine.Engine × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, signs1) => engine.Engine.signs_loop1.body self roots iter1
      signs1)
    (iter, signs)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::signs]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.signs
  (self : engine.Engine) (landed : wire.Landed) :
  Result ((core.result.Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) Abort) × engine.Engine)
  := do
  let squares ←
    wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
      0#usize 0#usize
  let s := alloc.vec.Vec.deref squares
  let roots ← moulin_core.field.Fp.inverse_roots s
  let i := alloc.vec.Vec.len roots
  let squared ←
    engine.Engine.signs_loop0 { start := 0#usize, «end» := i } roots true
  let r ← require squared Abort.NoSquare
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 := alloc.vec.Vec.deref squares
    let (signs, self1) ← engine.Engine.land self s1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) signs
    let i1 := alloc.vec.Vec.len v
    let (self2, signs1) ←
      engine.Engine.signs_loop1 { start := 0#usize, «end» := i1 } self1 roots
        signs
    ok (core.result.Result.Ok signs1, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
        (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::engine::bits]: loop body 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.engine.bits_loop.body
  (signs : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize signs i
    let f1 ←
      moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add
        moulin_core.field.Fp.ONE f
    let f2 ← engine.HALF
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 f1
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f3
    ok (cont (iter1, out1))

/-- [moulin_majority::engine::bits]: loop 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop]
def _root_.moulin_majority.engine.bits_loop
  (iter : core.ops.range.Range Std.Usize) (signs : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => engine.bits_loop.body signs iter1 out1)
    (iter, out)

/-- [moulin_majority::engine::bits]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.bits
  (signs : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len signs
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len signs
  engine.bits_loop { start := 0#usize, «end» := i1 } signs out

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::deals]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.deals
  (self : engine.Engine) : Result (Array deal.Deal 2#usize) := do
  let a ← fold.pieces self.sizes.products
  let k1 ← Array.index_usize a 0#usize
  let k2 ← Array.index_usize a 1#usize
  let i ← self.sizes.signs + self.sizes.masks
  let i1 ← 2#usize * k1
  let i2 ← 4#usize + i1
  let i3 ← 2#usize * k2
  let i4 ← i2 + i3
  let i5 ← suite.D * i4
  let i6 ← i + i5
  let i7 ← Array.index_usize self.sizes.kept 0#usize
  let i8 ← i7 + suite.D
  let i9 ← Array.index_usize self.sizes.kept 1#usize
  let i10 ← i9 + suite.DQ
  ok
    (Array.make 2#usize [
      { kept := false, counts := (Array.make 2#usize [ i6, suite.DQ ]) },
      { kept := true, counts := (Array.make 2#usize [ i8, i10 ]) }
      ])

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::squares]: loop body 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.engine.Engine.squares_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (r : relations.Relations) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relations.Relations)
    relations.Relations)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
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
    let r1 ← relations.Relations.product r f f1
    let r2 ←
      relations.Relations.close r1 moulin_core.field.Fp.ZERO
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, r2))

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::squares]: loop 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop]
def _root_.moulin_majority.engine.Engine.squares_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : relations.Relations) :
  Result relations.Relations
  := do
  loop
    (fun (iter1, r1) => engine.Engine.squares_loop.body s iter1 r1)
    (iter, r)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::squares]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.squares
  (self : engine.Engine) (ch : channel.Channel) (landed : wire.Landed) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × engine.Engine)
  := do
  let a ← engine.Engine.deals self
  let plain1 ← Array.index_usize a 0#usize
  let kept ← Array.index_usize a 1#usize
  let p ← Array.index_usize self.own 0#usize
  let (s, s1) ← deal.Deal.take plain1 ch p landed 0#usize
  let p1 ← Array.index_usize self.own 1#usize
  let p2 ← deal.Deal.take kept ch p1 landed 1#usize
  let p3 ← deal.none
  let p4 ← deal.none
  let b ←
    engine.Engine.deals_in
      {
        self
          with
          own := (Array.make 2#usize [ p3, p4 ]),
          work := { self.work with plain := s, next := self.sizes.signs },
          plain_q := s1,
          kept := p2
      }
  let r ←
    if b
    then relations.Relations.with_room self.sizes.products
    else ok self.work.relations
  let b1 ←
    engine.Engine.deals_in
      {
        self
          with
          own := (Array.make 2#usize [ p3, p4 ]),
          work := { plain := s, next := self.sizes.signs, relations := r },
          plain_q := s1,
          kept := p2
      }
  let i ← if b1
          then ok self.sizes.signs
          else ok 0#usize
  let r1 ← engine.Engine.squares_loop { start := 0#usize, «end» := i } s r
  let ((fields, entries), self1) ←
    engine.Engine.open
      {
        self
          with
          own := (Array.make 2#usize [ p3, p4 ]),
          work := { plain := s, next := self.sizes.signs, relations := r1 },
          plain_q := s1,
          kept := p2
      } ch self.sizes.signs
  let s2 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 100#u8, 101#u8, 97#u8, 108#u8, 116#u8 ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
  let f ← wire.Field.echo ch.group s2 s3
  let fields1 ← alloc.vec.Vec.push fields f
  let s4 ← channel.empty
  let entries1 ← alloc.vec.Vec.push entries s4
  ok ((fields1, entries1), self1)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::test]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.test
  (ch : channel.Channel) (landed : wire.Landed) :
  Result (core.result.Result Unit Abort)
  := do
  let dealers ← group.Group.dealers ch.group
  let olds ← group.Group.olds ch.group
  let s := alloc.vec.Vec.deref dealers
  let r ←
    open.at_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch.group
      landed 0#usize 2#usize s ch.group.f
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref dealers
    let r1 ←
      open.at_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar 
        ch.group landed 0#usize 3#usize s1 ch.group.f
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref olds
      let r2 ←
        open.at_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar 
          ch.group landed 0#usize 0#usize s2 ch.group.f
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s3 := alloc.vec.Vec.deref olds
        let r3 ←
          open.at_zero moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
            ch.group landed 0#usize 1#usize s3 ch.group.f
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s4 := alloc.vec.Vec.deref val
          let e ←
            extension.Ext.at 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s4 0#usize
          let s5 := alloc.vec.Vec.deref val
          let e1 ←
            extension.Ext.at 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s5 1#usize
          let e2 ←
            extension.Ext.Insts.CoreOpsArithMulExtExt.mul
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e1
          let s6 := alloc.vec.Vec.deref val
          let e3 ←
            extension.Ext.at 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s6 2#usize
          let b ←
            extension.Ext.Insts.CoreCmpPartialEqExt.eq
              moulin_core.field.Fp.Insts.CoreCmpPartialEqFp e2 e3
          require b Abort.FalseRelation
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [moulin_majority::engine::coin]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.coin
  (ch : channel.Channel) (landed : wire.Landed) (v : Std.Usize) :
  Result (core.result.Result (extension.Ext moulin_core.field.Fp 8#usize)
    Abort)
  := do
  let v1 ← group.Group.dealers ch.group
  let s := alloc.vec.Vec.deref v1
  let r ←
    open.at_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch.group
      landed 0#usize v s ch.group.f
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let e ←
      extension.Ext.at 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1 0#usize
    ok (core.result.Result.Ok e)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (extension.Ext moulin_core.field.Fp 8#usize) (core.convert.FromSame
      Abort) residual

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::last]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.last
  (self : engine.Engine) (ch : channel.Channel) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    engine.Engine)
  := do
  let r ← engine.coin ch landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← fold.pieces self.sizes.products
    let i ← Array.index_usize a 1#usize
    let b ← fold.misses val i
    let r1 ← require b Abort.BadCoin
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (s, index_mut_back) ← Array.index_mut_usize self.fits 0#usize
      let (points, s1) ←
        core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
          (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes)) s
      let a1 := index_mut_back s1
      let b1 ← engine.Engine.deals_in { self with fits := a1 }
      let points1 ←
        if b1
        then
          do
          let s2 ← Array.index_usize self.folded 0#usize
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s2
          let s3 := alloc.vec.Vec.deref v
          let e ← fold.second_fold val s3
          let s4 ← lift (Array.to_slice e)
          let v1 ←
            alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone
              s4
          let left ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
          let s5 ← Array.index_usize self.folded 1#usize
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s5
          let s6 := alloc.vec.Vec.deref v2
          let e1 ← fold.second_fold val s6
          let s7 ← lift (Array.to_slice e1)
          let left1 ←
            moulin_core.secret.SecretVec.extend_from_slice
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes left s7
          let a2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize
              (zeroize.Zeroize.Blanket
              (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))) self.z
          let e2 ← Array.index_usize a2 0#usize
          let v3 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) self.h
          let s8 := alloc.vec.Vec.deref v3
          let e3 ← fold.second_value val e2 s8
          let s9 ← lift (Array.to_slice e3)
          let left2 ←
            moulin_core.secret.SecretVec.extend_from_slice
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes left1 s9
          let v4 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) left2
          let s10 := alloc.vec.Vec.deref v4
          let s11 ←
            channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s10
          let v5 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes) s11
          let s12 := alloc.vec.Vec.deref v5
          let points2 ←
            moulin_core.secret.SecretVec.extend_from_slice
              U8.Insts.ZeroizeDefaultIsZeroes points s12
          let s13 ← Array.index_usize a1 1#usize
          let v6 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes) s13
          let s14 := alloc.vec.Vec.deref v6
          moulin_core.secret.SecretVec.extend_from_slice
            U8.Insts.ZeroizeDefaultIsZeroes points2 s14
        else ok points
      let s2 ←
        lift (Array.to_slice
          (Array.make 4#usize [ 103#u8, 97#u8, 116#u8, 101#u8 ]))
      let v ← moulin_core.pack.Vector.values suite.D
      let v1 ← moulin_core.pack.Vector.values_q suite.DQ
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
      let field ← wire.Field.echo ch.group s2 s3
      let v2 ← group.Group.dealers ch.group
      let s4 := alloc.vec.Vec.deref v2
      let i1 ← 3#usize * suite.D
      let v3 ← moulin_core.pack.Vector.values i1
      let v4 ← moulin_core.pack.Vector.values suite.D
      let s5 ← lift (Array.to_slice (Array.make 2#usize [ v3, v4 ]))
      let f ← wire.Field.and field s4 s5
      let p ← channel.single f points1
      ok (core.result.Result.Ok p, { self with fits := a1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
          (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::own_values]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.own_values
  (self : engine.Engine) (n : Std.Usize) (count : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← self.sizes.signs + self.sizes.masks
  let «at» ← i + n
  let b ← engine.Engine.deals_in self
  let a ←
    if b
    then
      do
      let i1 ← «at» + count
      ok (Array.make 2#usize [ «at», i1 ] : Array Std.Usize 2#usize)
    else ok (Array.repeat 2#usize 0#usize)
  let «from» ← Array.index_usize a 0#usize
  let «to» ← Array.index_usize a 1#usize
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.work.plain
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    moulin_core.field.Fp) v { start := «from», «end» := «to» }

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::masked]: loop body 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.engine.Engine.masked_loop.body
  (h : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (masks : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some e =>
    let e1 ← Slice.index_usize h e
    let e2 ←
      extension.Ext.at 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar masks e
    let e3 ←
      extension.Ext.Insts.CoreOpsArithSubExtExt.sub
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1 e2
    let s ← lift (Array.to_slice e3)
    let values1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values s
    ok (cont (iter1, values1))

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::masked]: loop 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop]
def _root_.moulin_majority.engine.Engine.masked_loop
  (iter : core.ops.range.Range Std.Usize)
  (h : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (masks : Slice moulin_core.field.Fp)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, values1) => engine.Engine.masked_loop.body h masks iter1
      values1)
    (iter, values)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::masked]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.masked
  (self : engine.Engine) (ch : channel.Channel)
  (h : Slice (extension.Ext moulin_core.field.Fp 8#usize)) (n : Std.Usize)
  (count : Std.Usize) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let i ← suite.D * count
  let masks ← engine.Engine.own_values self n i
  let i1 := Slice.len h
  let i2 ← suite.D * i1
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i2
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i3 := Slice.len h
  let values1 ←
    engine.Engine.masked_loop { start := 0#usize, «end» := i3 } h masks values
  let i4 ← suite.D * count
  engine.Engine.summed ch values1 i4

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::fold]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.fold
  (self : engine.Engine) (ch : channel.Channel) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    engine.Engine)
  := do
  let r ← engine.coin ch landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← fold.pieces self.sizes.products
    let h ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) (alloc.vec.Vec.new
        (extension.Ext moulin_core.field.Fp 8#usize))
    let k1 ← Array.index_usize a 0#usize
    let k2 ← Array.index_usize a 1#usize
    let (o, o1) := core.option.Option.take self.claim
    let (a1, s, h1) ←
      match o with
      | none => ok (self.folded, self.z, h)
      | some claim =>
        do
        let i ← 2#usize * k1
        let i1 ← i + 1#usize
        let i2 ← suite.D * i1
        let i3 ← 2#usize * suite.D
        let pair ← engine.Engine.own_values { self with claim := o1 } i2 i3
        let e ←
          extension.Ext.at 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar pair 0#usize
        let e1 ←
          extension.Ext.at 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar pair 1#usize
        let a2 ←
          fold.first_fold (Array.make 2#usize [ k1, k2 ]) val claim
            (Array.make 2#usize [ e, e1 ])
        let a3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))) claim.z
        let e2 ← Array.index_usize a3 0#usize
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) self.h
        let s1 := alloc.vec.Vec.deref v
        let e3 ← fold.first_value k1 val e2 s1
        let (a4, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))) self.z
        let a5 ← Array.update a4 0#usize e3
        let s2 ← Array.index_usize a2 0#usize
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s2
        let s3 := alloc.vec.Vec.deref v1
        let s4 ← Array.index_usize a2 1#usize
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s4
        let s5 := alloc.vec.Vec.deref v2
        let h2 ← fold.second_products s3 s5
        let s6 := deref_mut_back a5
        ok (a2, s6, h2)
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) h1
    let s1 := alloc.vec.Vec.deref v
    let i ← 2#usize * k1
    let i1 ← i + 3#usize
    let i2 ← suite.D * i1
    let i3 ← 2#usize * k2
    let p ←
      engine.Engine.masked { self with claim := o1, folded := a1, z := s } ch
        s1 i2 i3
    ok (core.result.Result.Ok p,
      { self with claim := o1, folded := a1, z := s })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::engine::coin_field]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.coin_field
  (ch : channel.Channel) (form : Slice moulin_core.pack.Vector) :
  Result wire.Field
  := do
  let v ← group.Group.dealers ch.group
  let s := alloc.vec.Vec.deref v
  wire.Field.plain ch.group wire.Route.List s form

/-- [moulin_majority::engine::quads]: loop body 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.engine.quads_loop.body
  (values : Slice moulin_core.field.Fp) (plus : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))) (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let e1 ←
      extension.Ext.at 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar values e
    let e2 ←
      extension.Ext.at 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar plus e
    let e3 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1 e2
    let out1 ←
      moulin_core.secret.SecretVec.push
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) out e3
    ok (cont (iter1, out1))

/-- [moulin_majority::engine::quads]: loop 0:
    Source: 'moulin/majority/src/engine.rs' -/
@[rust_loop]
def _root_.moulin_majority.engine.quads_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (plus : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  loop
    (fun (iter1, out1) => engine.quads_loop.body values plus iter1 out1)
    (iter, out)

/-- [moulin_majority::engine::quads]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.quads
  (values : Slice moulin_core.field.Fp) (plus : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  let i := Slice.len values
  let i1 ← i / suite.D
  let v :=
    alloc.vec.Vec.with_capacity (extension.Ext moulin_core.field.Fp 8#usize) i1
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) v
  let i2 := Slice.len values
  let i3 ← i2 / suite.D
  engine.quads_loop { start := 0#usize, «end» := i3 } values plus out

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::next_coin]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.next_coin
  (self : engine.Engine) (ch : channel.Channel) (landed : wire.Landed)
  (n : Std.Usize) (coin : Std.Usize) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × engine.Engine)
  := do
  let sums ←
    wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
      0#usize 0#usize
  let b ← engine.Engine.deals_in self
  let self1 ←
    if b
    then
      do
      let s := alloc.vec.Vec.deref sums
      let i := alloc.vec.Vec.len sums
      let s1 ← engine.Engine.own_values self n i
      let s2 ← engine.quads s s1
      ok { self with h := s2 }
    else ok self
  let v ← moulin_core.pack.Vector.values suite.D
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let f ← engine.coin_field ch s
  let s1 ← engine.Engine.own_values self1 coin suite.D
  let s2 ← channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
  let p ← channel.single f s2
  ok (p, self1)

/-- [moulin_majority::engine::coin_q]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.coin_q
  (ch : channel.Channel) (landed : wire.Landed) (v : Std.Usize) :
  Result (core.result.Result (extension.Ext moulin_core.field.Fq 16#usize)
    Abort)
  := do
  let v1 ← group.Group.dealers ch.group
  let s := alloc.vec.Vec.deref v1
  let r ←
    open.at_zero moulin_core.field.Fq.Insts.Moulin_coreFieldScalar ch.group
      landed 0#usize v s ch.group.f
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let e ←
      extension.Ext.Insts.Moulin_coreFieldElement.read 16#usize
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s1 0#usize
    ok (core.result.Result.Ok e)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (extension.Ext moulin_core.field.Fq 16#usize) (core.convert.FromSame
      Abort) residual

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::join]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.join
  (self : engine.Engine) (ch : channel.Channel) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    engine.Engine)
  := do
  let r ← engine.coin ch landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← engine.coin_q ch landed 1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a ← fold.pieces self.sizes.products
      let k1 ← Array.index_usize a 0#usize
      let k2 ← Array.index_usize a 1#usize
      let h ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))
          (alloc.vec.Vec.new (extension.Ext moulin_core.field.Fp 8#usize))
      let b ← channel.Channel.is_party ch
      let (p, a1) ←
        if b
        then
          do
          let s ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
          let (s1, s2) := self.kept
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
          let s3 := alloc.vec.Vec.deref v
          let s4 ←
            open.fit_sum moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
              (extension.Ext.Insts.Moulin_coreFieldElement 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) val s s3
          let v1 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
          let s5 := alloc.vec.Vec.deref v1
          let s6 ←
            channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s5
          massert (0#usize < 2#usize)
          let (s7, index_mut_back) ← Array.index_mut_usize self.fits 0#usize
          let a2 := index_mut_back s7
          let a3 ← Array.update a2 0#usize s6
          let (s8, index_mut_back1) ← Array.index_mut_usize a3 0#usize
          let s9 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fq))
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
          let s10 := alloc.vec.Vec.deref v2
          let s11 ←
            open.fit_sum moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
              (extension.Ext.Insts.Moulin_coreFieldElement 16#usize
              moulin_core.field.Fq.Insts.Moulin_coreFieldScalar) val1 s9 s10
          let v3 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s11
          let s12 := alloc.vec.Vec.deref v3
          let s13 ←
            channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s12
          let v4 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes) s13
          let s14 := alloc.vec.Vec.deref v4
          let s15 ←
            moulin_core.secret.SecretVec.extend_from_slice
              U8.Insts.ZeroizeDefaultIsZeroes s8 s14
          let a4 := index_mut_back1 s15
          ok (self.kept, a4)
        else ok (self.kept, self.fits)
      let b1 ← engine.Engine.deals_in { self with kept := p, fits := a1 }
      let (w, o, a2, h1) ←
        if b1
        then
          do
          let s ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
              self.work.plain
          let s1 := alloc.vec.Vec.deref v
          let s2 ←
            open.fit_sum moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
              (extension.Ext.Insts.Moulin_coreFieldElement 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) val s s1
          let v1 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
          let s3 := alloc.vec.Vec.deref v1
          let s4 ←
            channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s3
          massert (1#usize < 2#usize)
          let (s5, index_mut_back) ← Array.index_mut_usize a1 1#usize
          let a3 := index_mut_back s5
          let a4 ← Array.update a3 1#usize s4
          let (r2, r3) ←
            core.mem.take relations.Relations.Insts.CoreDefaultDefault
              self.work.relations
          let claim ← relations.Relations.join r2 val val
          let h2 ← fold.first_products (Array.make 2#usize [ k1, k2 ]) claim
          ok ({ self.work with relations := r3 }, some claim, a4, h2)
        else ok (self.work, self.claim, a1, h)
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) h1
      let s := alloc.vec.Vec.deref v
      let i ← 3#usize * suite.D
      let i1 ← 2#usize * k1
      let i2 ← i1 - 2#usize
      let p1 ←
        engine.Engine.masked
          { self with work := w, kept := p, claim := o, fits := a2 } ch s i i2
      ok (core.result.Result.Ok p1,
        { self with work := w, kept := p, claim := o, fits := a2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
          (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::check]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.check
  (self : engine.Engine) (ch : channel.Channel) (landed : wire.Landed)
  (step : Std.Usize) :
  Result ((core.result.Result (Option ((alloc.vec.Vec wire.Field) ×
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))) Abort)
    × engine.Engine)
  := do
  let a ← fold.pieces self.sizes.products
  let k1 ← Array.index_usize a 0#usize
  match step.val with
  | 1 =>
    let (r, self1) ← engine.Engine.join self ch landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (some val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | 2 =>
    let i ← 3#usize * suite.D
    let (p, self1) ← engine.Engine.next_coin self ch landed i suite.D
    ok (core.result.Result.Ok (some p), self1)
  | 3 =>
    let (r, self1) ← engine.Engine.fold self ch landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (some val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | 4 =>
    let i ← 2#usize * k1
    let i1 ← i + 3#usize
    let i2 ← suite.D * i1
    let i3 ← 2#usize * suite.D
    let (p, self1) ← engine.Engine.next_coin self ch landed i2 i3
    ok (core.result.Result.Ok (some p), self1)
  | 5 =>
    let (r, self1) ← engine.Engine.last self ch landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (some val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | _ =>
    let r ← engine.Engine.test ch landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok none, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame Abort) residual
      ok (r1, self)

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::check_start]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.check_start
  (self : engine.Engine) (ch : channel.Channel) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let s ← engine.Engine.own_values self 0#usize suite.D
  let points ←
    channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.plain_q
  let s1 := alloc.vec.Vec.deref v
  let s2 ← channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s1
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v1
  let points1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      U8.Insts.ZeroizeDefaultIsZeroes points s3
  let v2 ← moulin_core.pack.Vector.values suite.D
  let v3 ← moulin_core.pack.Vector.values_q suite.DQ
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ v2, v3 ]))
  let f ← engine.coin_field ch s4
  channel.single f points1

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::deal]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.deal
  (self : engine.Engine) (ch : channel.Channel) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × engine.Engine)
  := do
  let a ← engine.Engine.deals self
  let plain1 ← Array.index_usize a 0#usize
  let kept ← Array.index_usize a 1#usize
  let p ← deal.Deal.send plain1 ch
  let p1 ← deal.Deal.send kept ch
  let (a1, first) := p
  let (b, second) := p1
  let f ← deal.Deal.field plain1 ch.group
  let fields ← alloc.vec.Vec.push (alloc.vec.Vec.new wire.Field) f
  let f1 ← deal.Deal.field kept ch.group
  let fields1 ← alloc.vec.Vec.push fields f1
  let entries ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (moulin_core.secret.Secret
      (alloc.vec.Vec Std.U8))) first
  let entries1 ← alloc.vec.Vec.push entries second
  ok ((fields1, entries1), { self with own := (Array.make 2#usize [ a1, b ]) })

/-- [moulin_majority::engine::{moulin_majority::engine::Engine}::new]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Engine.new (sizes : engine.Sizes) : Result engine.Engine := do
  let p ← deal.none
  let p1 ← deal.none
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) (alloc.vec.Vec.new
      (extension.Ext moulin_core.field.Fp 8#usize))
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) (alloc.vec.Vec.new
      (extension.Ext moulin_core.field.Fp 8#usize))
  let work ← coins.Work.Insts.CoreDefaultDefault.default
  let plain_q ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fq)
  let e ←
    extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let z ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize
      (zeroize.Zeroize.Blanket (extension.Ext.Insts.ZeroizeDefaultIsZeroes
      8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)))
      (Array.make 1#usize [ e ])
  let h ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) (alloc.vec.Vec.new
      (extension.Ext moulin_core.field.Fp 8#usize))
  let p2 ← deal.none
  let s2 ← channel.empty
  let s3 ← channel.empty
  ok
    {
      sizes,
      own := (Array.make 2#usize [ p, p1 ]),
      work,
      plain_q,
      kept := p2,
      next_kept := sizes.first,
      claim := none,
      folded := (Array.make 2#usize [ s, s1 ]),
      z,
      h,
      fits := (Array.make 2#usize [ s2, s3 ])
    }

/-- [moulin_majority::engine::{impl core::clone::Clone for moulin_majority::engine::Sizes}::clone]:
    Source: 'moulin/majority/src/engine.rs' -/
def _root_.moulin_majority.engine.Sizes.Insts.CoreCloneClone.clone
  (self : engine.Sizes) : Result engine.Sizes := do
  ok self

/-- Trait implementation: [moulin_majority::engine::{impl core::clone::Clone for moulin_majority::engine::Sizes}]
    Source: 'moulin/majority/src/engine.rs' -/
@[reducible]
def _root_.moulin_majority.engine.Sizes.Insts.CoreCloneClone : core.clone.Clone engine.Sizes := {
  clone := engine.Sizes.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::engine::{impl core::marker::Copy for moulin_majority::engine::Sizes}]
    Source: 'moulin/majority/src/engine.rs' -/
@[reducible]
def _root_.moulin_majority.engine.Sizes.Insts.CoreMarkerCopy : core.marker.Copy engine.Sizes := {
  cloneInst := engine.Sizes.Insts.CoreCloneClone
}

end moulin_majority
