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
import Rust.MoulinMajority.Funs.Fold
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.Open
import Rust.MoulinMajority.Funs.PackedLayout
import Rust.MoulinMajority.Funs.PackedMod
import Rust.MoulinMajority.Funs.PackedVerify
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

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::test]: loop body 1:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.finish.Packed.test_loop0_loop0.body
  (rows : alloc.vec.Vec moulin_core.field.Fp)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : extension.Ext moulin_core.field.Fp 8#usize)
  (y : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    moulin_core.field.Fp 8#usize) × (extension.Ext moulin_core.field.Fp
    8#usize)) ((extension.Ext moulin_core.field.Fp 8#usize) × (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some j =>
    let s1 := alloc.vec.Vec.deref rows
    let i ← 2#usize * j
    let e ←
      extension.Ext.at 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1 i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) weights s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let e1 ←
      extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e f
    let x1 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar x e1
    let s2 := alloc.vec.Vec.deref rows
    let i1 ← 2#usize * j
    let i2 ← i1 + 1#usize
    let e2 ←
      extension.Ext.at 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2 i2
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) weights s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 j
    let e3 ←
      extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e2
        f1
    let y1 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar y e3
    ok (cont (iter1, x1, y1))

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::test]: loop 1:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.finish.Packed.test_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec moulin_core.field.Fp)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (s : Std.Usize) (x : extension.Ext moulin_core.field.Fp 8#usize)
  (y : extension.Ext moulin_core.field.Fp 8#usize) :
  Result ((extension.Ext moulin_core.field.Fp 8#usize) × (extension.Ext
    moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (iter1, x1, y1) => packed.finish.Packed.test_loop0_loop0.body rows
      weights s iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::test]: loop body 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.finish.Packed.test_loop0.body
  (self : packed.Packed) (rows : alloc.vec.Vec moulin_core.field.Fp)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some s =>
    let x ←
      extension.Ext.ZERO
        8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
    let y ←
      extension.Ext.ZERO
        8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
    let i ← self.l.d + 1#usize
    let (x1, y1) ←
      packed.finish.Packed.test_loop0_loop0 { start := 0#usize, «end» := i }
        rows weights s x y
    let e ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar x1 y1
    let products1 ← alloc.vec.Vec.push products e
    ok (cont (iter1, products1))

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::test]: loop 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.finish.Packed.test_loop0
  (self : packed.Packed) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec moulin_core.field.Fp)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (products : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (iter1, products1) => packed.finish.Packed.test_loop0.body self rows
      weights iter1 products1)
    (iter, products)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::test]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.test
  (self : packed.Packed) (ch : channel.Channel) (landed : wire.Landed) :
  Result (core.result.Result Unit Abort)
  := do
  let olds ← group.Group.olds ch.group
  let s := alloc.vec.Vec.deref olds
  let r ←
    open.at_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch.group
      landed 0#usize 0#usize s self.l.d
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 := alloc.vec.Vec.deref olds
    let r1 ←
      open.at_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar 
        ch.group landed 0#usize 1#usize s1 self.l.d
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref ch.group.holders
      let r2 ←
        open.at_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar 
          ch.group landed 0#usize 2#usize s2 ch.group.f
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s3 := alloc.vec.Vec.deref ch.group.holders
        let r3 ←
          open.at_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
            ch.group landed 0#usize 3#usize s3 ch.group.f
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s4 := alloc.vec.Vec.deref ch.group.holders
          let r4 ←
            open.at_zero moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
              ch.group landed 0#usize 4#usize s4 ch.group.f
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i ← self.l.d + 1#usize
            let s5 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                Std.Usize) olds { «end» := i }
            let rows ←
              wire.Landed.rows
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
                0#usize 0#usize s5
            let i1 ← self.l.d + 1#usize
            let s6 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                Std.U8) ch.group.old { «end» := i1 }
            let base ←
              moulin_core.shamir.numbers
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s6
            let s7 := alloc.vec.Vec.deref base
            let i2 ← self.l.d + 1#usize
            let v ←
              packed.layout.slots
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar 0#usize
                self.l.k
            let s8 := alloc.vec.Vec.deref v
            let weights ←
              packed.layout.weights
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s7 i2 s8
            let products ←
              packed.finish.Packed.test_loop0 self
                { start := 0#usize, «end» := self.l.k } rows weights
                (alloc.vec.Vec.new (extension.Ext moulin_core.field.Fp
                8#usize))
            let s9 := alloc.vec.Vec.deref products
            let e ← packed.verify.over_slots self.sigma s9
            let s10 := alloc.vec.Vec.deref val
            let e1 ←
              extension.Ext.at 8#usize
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s10 0#usize
            let s11 := alloc.vec.Vec.deref val
            let e2 ←
              extension.Ext.at 8#usize
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s11 1#usize
            let e3 ←
              extension.Ext.Insts.CoreOpsArithMulExtExt.mul
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1 e2
            let e4 ←
              extension.Ext.Insts.CoreOpsArithAddExtExt.add
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e3
            let s12 := alloc.vec.Vec.deref val
            let e5 ←
              extension.Ext.at 8#usize
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s12 2#usize
            let b ←
              extension.Ext.Insts.CoreCmpPartialEqExt.eq
                moulin_core.field.Fp.Insts.CoreCmpPartialEqFp e4 e5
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
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::last]: loop body 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.finish.Packed.last_loop.body
  (v : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
  (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize))
  (s : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (points : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some p =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
        moulin_core.field.Fp 8#usize))) 2#usize)) v p
    let s2 ← Array.index_usize a1 0#usize
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s2
    let s3 := alloc.vec.Vec.deref v1
    let e ← fold.second_fold r s3
    let s4 ← lift (Array.to_slice e)
    let v2 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s4
    let left ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
        moulin_core.field.Fp 8#usize))) 2#usize)) v p
    let s5 ← Array.index_usize a2 1#usize
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s5
    let s6 := alloc.vec.Vec.deref v3
    let e1 ← fold.second_fold r s6
    let s7 ← lift (Array.to_slice e1)
    let left1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes left s7
    let left2 ←
      if p = 1#usize
      then
        do
        let a3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))) s
        let e2 ← Array.index_usize a3 0#usize
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s1
        let s8 := alloc.vec.Vec.deref v4
        let e3 ← fold.second_value r e2 s8
        let s9 ← lift (Array.to_slice e3)
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes left1 s9
      else ok left1
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) left2
    let s8 := alloc.vec.Vec.deref v4
    let s9 ← channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s8
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s9
    let s10 := alloc.vec.Vec.deref v5
    let points1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes points s10
    let s11 ← Array.index_usize a p
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s11
    let s12 := alloc.vec.Vec.deref v6
    let points2 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes points1 s12
    ok (cont (iter1, points2))

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::last]: loop 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.finish.Packed.last_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
  (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize))
  (s : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (points : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, points1) => packed.finish.Packed.last_loop.body v s s1 a r
      iter1 points1)
    (iter, points)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::last]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.last
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    packed.Packed)
  := do
  let r ← engine.coin e.ch landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let points ← packed.none U8.Insts.ZeroizeDefaultIsZeroes
    let i ← Array.index_usize self.l.pieces 1#usize
    let b ← fold.misses val i
    let r1 ← require b Abort.BadCoin
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := alloc.vec.Vec.len self.folded
      let points1 ←
        packed.finish.Packed.last_loop { start := 0#usize, «end» := i1 }
          self.folded self.z self.h self.fits val points
      let s ←
        lift (Array.to_slice
          (Array.make 4#usize [ 103#u8, 97#u8, 116#u8, 101#u8 ]))
      let i2 ← 2#usize * suite.D
      let v ← moulin_core.pack.Vector.values i2
      let v1 ← moulin_core.pack.Vector.values suite.D
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
      let field ← wire.Field.echo e.ch.group s s1
      let i3 ← 3#usize * suite.D
      let v2 ← moulin_core.pack.Vector.values i3
      let v3 ← moulin_core.pack.Vector.values suite.D
      let v4 ← moulin_core.pack.Vector.values_q suite.DQ
      let s2 := alloc.vec.Vec.deref e.ch.group.holders
      let s3 ← lift (Array.to_slice (Array.make 3#usize [ v2, v3, v4 ]))
      let f ← wire.Field.and field s2 s3
      let p ← channel.single f points1
      ok (core.result.Result.Ok p, self)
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

/-- [moulin_majority::packed::finish::part]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.part
  {T : Type} (all : Slice T) (first : Std.Usize) (count : Std.Usize) :
  Result (Slice T)
  := do
  let b ← core.slice.Slice.is_empty all
  if b
  then ok all
  else
    let i ← first + count
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
      all { start := first, «end» := i }

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::own]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.own
  (self : packed.Packed) (e : prepare.Early) (n : Std.Usize)
  (count : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.kept
  let s := alloc.vec.Vec.deref v
  let i ← packed.layout.Layout.rest self.l true
  let i1 ← i + moulin_core.dist.COORDINATES
  let i2 ← moulin_core.ntt.N * e.task.attempts
  let i3 ← i1 + i2
  let i4 ← i3 + n
  packed.finish.part s i4 count

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::summed]: loop body 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.finish.Packed.summed_loop.body
  (first : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (second : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (mu : extension.Ext moulin_core.field.Fp 8#usize)
  (masks : Slice moulin_core.field.Fp) (weight : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some x =>
    let b ← core.slice.Slice.is_empty second
    let more ←
      if b
      then
        extension.Ext.ZERO
          8#usize
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      else
        do
        let e ← Slice.index_usize second x
        let e1 ←
          extension.Ext.at 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar masks x
        let e2 ←
          extension.Ext.Insts.CoreOpsArithSubExtExt.sub
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e1
        extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
          e2 weight
    let e ← Slice.index_usize first x
    let e1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar mu e
    let e2 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1 more
    let s ← lift (Array.to_slice e2)
    let values1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values s
    ok (cont (iter1, values1))

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::summed]: loop 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.finish.Packed.summed_loop
  (iter : core.ops.range.Range Std.Usize)
  (first : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (second : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (mu : extension.Ext moulin_core.field.Fp 8#usize)
  (masks : Slice moulin_core.field.Fp) (weight : moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, values1) => packed.finish.Packed.summed_loop.body first second
      mu masks weight iter1 values1)
    (iter, values)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::summed]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.summed
  (self : packed.Packed) (e : prepare.Early)
  (first : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (second : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (masks : Std.Usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let olds ← group.Group.olds e.ch.group
  let values ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let b ← channel.Channel.is_party e.ch
  if b
  then
    let s := alloc.vec.Vec.deref e.ch.group.old
    let mu ← packed.verify.slot_weight s e.ch.me self.l.k self.sigma
    let i ← suite.D * count
    let masks1 ← packed.finish.Packed.own self e masks i
    let v ← group.Group.dealers e.ch.group
    let s1 := alloc.vec.Vec.deref v
    let weight ←
      group.Group.weight moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        e.ch.group s1 e.ch.me
    let values1 ←
      packed.finish.Packed.summed_loop { start := 0#usize, «end» := count }
        first second values mu masks1 weight
    let s2 := alloc.vec.Vec.deref olds
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s4 ←
      channel.Channel.pad moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        e.ch suite.OPEN_PAD e.ch.round s2 s3
    let s5 := alloc.vec.Vec.deref olds
    let i1 ← suite.D * count
    let v2 ← moulin_core.pack.Vector.values i1
    let s6 ← lift (Array.to_slice (Array.make 1#usize [ v2 ]))
    let f ← wire.Field.plain e.ch.group wire.Route.Sum s5 s6
    let v3 := deref_mut_back1 s4
    let values2 := deref_mut_back v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values2
    let s7 := alloc.vec.Vec.deref v4
    let s8 ← channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s7
    channel.single f s8
  else
    let s := alloc.vec.Vec.deref olds
    let i ← suite.D * count
    let v ← moulin_core.pack.Vector.values i
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let f ← wire.Field.plain e.ch.group wire.Route.Sum s s1
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let s2 := alloc.vec.Vec.deref v1
    let s3 ← channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
    channel.single f s3

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::fold]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.fold
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    packed.Packed)
  := do
  let (parts, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault packed.verify.Part)
      self.parts
  let k1 ← Array.index_usize self.l.pieces 0#usize
  let k2 ← Array.index_usize self.l.pieces 1#usize
  let r ← engine.coin e.ch landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let first ←
      packed.none (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)
    let second ←
      packed.none (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)
    let b ← channel.Channel.is_party e.ch
    let (w, v1, first1) ←
      if b
      then
        do
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            packed.verify.Part) parts 0#usize
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.work.plain
        let i ← Array.index_usize self.l.counts 0#usize
        let i1 ← 3#usize * suite.D
        let i2 ← i - i1
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            moulin_core.field.Fp) v2 { start := i2 }
        let a ← packed.verify.Part.fold p (Array.make 2#usize [ k1, k2 ]) val s
        let v3 ← alloc.vec.Vec.push self.folded a
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
            moulin_core.field.Fp 8#usize))) 2#usize)) v3 0#usize
        let s1 ← Array.index_usize a1 0#usize
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s1
        let s2 := alloc.vec.Vec.deref v4
        let a2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
            moulin_core.field.Fp 8#usize))) 2#usize)) v3 0#usize
        let s3 ← Array.index_usize a2 1#usize
        let v5 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s3
        let s4 := alloc.vec.Vec.deref v5
        let first2 ← fold.second_products s2 s4
        let s5 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
        ok ({ self.work with plain := s5 }, v3, first2)
      else ok (self.work, self.folded, first)
    let b1 ←
      packed.Packed.holds { self with work := w, parts := v, folded := v1 }
    let (v2, s) ←
      if b1
      then
        do
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            packed.verify.Part) parts 1#usize
        let i ← 2#usize * k1
        let i1 ← i + 2#usize
        let i2 ← suite.D * i1
        let i3 ← 2#usize * suite.D
        let s1 ←
          packed.finish.Packed.own
            { self with work := w, parts := v, folded := v1 } e i2 i3
        let a ←
          packed.verify.Part.fold p (Array.make 2#usize [ k1, k2 ]) val s1
        let v3 ← alloc.vec.Vec.push v1 a
        let a1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))) self.z
        let e1 ← Array.index_usize a1 0#usize
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) self.h
        let s2 := alloc.vec.Vec.deref v4
        let e2 ← fold.first_value k1 val e1 s2
        let (a2, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))) self.z
        let a3 ← Array.update a2 0#usize e2
        let s3 := deref_mut_back a3
        ok (v3, s3)
      else ok (v1, self.z)
    let v3 ← group.Group.dealers e.ch.group
    let s1 := alloc.vec.Vec.deref v3
    let b2 ← channel.Channel.among e.ch s1
    let second1 ←
      if b2
      then
        do
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
            moulin_core.field.Fp 8#usize))) 2#usize)) v2 1#usize
        let s2 ← Array.index_usize a 0#usize
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s2
        let s3 := alloc.vec.Vec.deref v4
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
            moulin_core.field.Fp 8#usize))) 2#usize)) v2 1#usize
        let s4 ← Array.index_usize a1 1#usize
        let v5 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s4
        let s5 := alloc.vec.Vec.deref v5
        fold.second_products s3 s5
      else ok second
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) first1
    let s2 := alloc.vec.Vec.deref v4
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) second1
    let s3 := alloc.vec.Vec.deref v5
    let i ← 2#usize * k1
    let i1 ← i + 4#usize
    let i2 ← suite.D * i1
    let i3 ← 2#usize * k2
    let p ←
      packed.finish.Packed.summed
        { self with work := w, parts := v, folded := v2, z := s } e s2 s3 i2 i3
    ok (core.result.Result.Ok p,
      { self with work := w, parts := v, folded := v2, z := s })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, { self with parts := v })

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::next_coin]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.next_coin
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed)
  (n : Std.Usize) (coin : Std.Usize) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × packed.Packed)
  := do
  let sums ←
    wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
      0#usize 0#usize
  let b ← packed.Packed.holds self
  let self1 ←
    if b
    then
      do
      let s := alloc.vec.Vec.deref sums
      let i := alloc.vec.Vec.len sums
      let s1 ← packed.finish.Packed.own self e n i
      let s2 ← engine.quads s s1
      ok { self with h := s2 }
    else ok self
  let v ← moulin_core.pack.Vector.values suite.D
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let f ← engine.coin_field e.ch s
  let s1 ← packed.finish.Packed.own self1 e coin suite.D
  let s2 ← channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
  let p ← channel.single f s2
  ok (p, self1)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::second]: loop body 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.finish.Packed.second_loop.body
  (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : extension.Ext moulin_core.field.Fp 8#usize) (last : Std.Usize)
  (a : extension.Ext moulin_core.field.Fp 8#usize)
  (b : extension.Ext moulin_core.field.Fp 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (due : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))) (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done due)
  | some s2 =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← i * s2
    let i2 ← s2 + 1#usize
    let i3 ← i * i2
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i1, «end» := i3 }
    let s4 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
    let nonces ←
      moulin_core.field.weigh moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        (extension.Ext.Insts.Moulin_coreFieldElement 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) r s3 s4
    let e ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar a nonces
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let i4 ← last * s2
    let i5 ← s2 + 1#usize
    let i6 ← last * i5
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v1 { start := i4, «end» := i6 }
    let s6 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
    let e1 ←
      moulin_core.field.weigh moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        (extension.Ext.Insts.Moulin_coreFieldElement 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) r s5 s6
    let e2 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar b e1
    let e3 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e2
    let due1 ←
      moulin_core.secret.SecretVec.push
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) due e3
    ok (cont (iter1, due1))

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::second]: loop 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.finish.Packed.second_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : extension.Ext moulin_core.field.Fp 8#usize) (last : Std.Usize)
  (due : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a : extension.Ext moulin_core.field.Fp 8#usize)
  (b : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  loop
    (fun (iter1, due1) => packed.finish.Packed.second_loop.body i s s1 r last a
      b iter1 due1)
    (iter, due)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::second]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.second
  (self : packed.Packed) (r : extension.Ext moulin_core.field.Fp 8#usize)
  (count : Std.Usize) :
  Result (packed.verify.Part × packed.Packed)
  := do
  let last ← packed.layout.Layout.shown self.l 11#usize
  let due ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) (alloc.vec.Vec.new
      (extension.Ext moulin_core.field.Fp 8#usize))
  let (r1, r2) ←
    core.mem.take relations.Relations.Insts.CoreDefaultDefault self.second
  let i ← lift (UScalar.cast .U64 count)
  let i1 ← i + 1#u64
  let e ←
    extension.Ext.pow moulin_core.field.Fp.Insts.Moulin_coreFieldScalar r i1
  let claim ← relations.Relations.join r1 e r
  let i2 ← 2#usize * self.l.roots
  let i3 ← packed.layout.Layout.zeroed self.l 4#usize
  let i4 ← i2 + i3
  let i5 ← packed.layout.Layout.shown self.l 5#usize
  let i6 ← i4 + i5
  let i7 ← lift (UScalar.cast .U64 i6)
  let a ←
    extension.Ext.pow moulin_core.field.Fp.Insts.Moulin_coreFieldScalar r i7
  let i8 ← count - last
  let i9 ← lift (UScalar.cast .U64 i8)
  let b ←
    extension.Ext.pow moulin_core.field.Fp.Insts.Moulin_coreFieldScalar r i9
  let due1 ←
    packed.finish.Packed.second_loop { start := 0#usize, «end» := self.l.k }
      self.l.b self.nonces self.tied r last due a b
  let a1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))) claim.z
  let e1 ← Array.index_usize a1 0#usize
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) due1
  let s := alloc.vec.Vec.deref v
  let e2 ← packed.verify.over_slots self.sigma s
  let e3 ←
    extension.Ext.Insts.CoreOpsArithAddExtExt.add
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1 e2
  let (a2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))) claim.z
  let a3 ← Array.update a2 0#usize e3
  let s1 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s2 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s3 := deref_mut_back a3
  ok
    ({
       claim := { claim with z := s3 },
       «at» := 0#usize,
       wide := (alloc.vec.Vec.new (extension.Ext moulin_core.field.Fp 8#usize))
     }, { self with nonces := s1, tied := s2, second := r2 })

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::first]: loop body 1:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.finish.Packed.first_loop0_loop0.body
  (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (x : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some u =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← i * u
    let i2 ← i1 + x
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i2
    let column1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes column f
    ok (cont (iter1, column1))

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::first]: loop 1:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.finish.Packed.first_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (x : Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, column1) => packed.finish.Packed.first_loop0_loop0.body i s x
      iter1 column1)
    (iter, column)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::first]: loop body 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.finish.Packed.first_loop0.body
  (i : Std.Usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (weight : extension.Ext moulin_core.field.Fp 8#usize)
  (step : extension.Ext moulin_core.field.Fp 8#usize)
  (iter : core.ops.range.Range Std.Usize) (claim : relations.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relations.Claim)
    relations.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done claim)
  | some x =>
    let column ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
    let i2 ← i1 / i
    let column1 ←
      packed.finish.Packed.first_loop0_loop0 { start := 1#usize, «end» := i2 }
        i s x column
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v x
    let e ←
      extension.Ext.of 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar f
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) column1
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
    let e1 ←
      moulin_core.field.weigh moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        (extension.Ext.Insts.Moulin_coreFieldElement 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) step s1 s2
    let e2 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e1
    let e3 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar weight e2
    let e4 ←
      extension.Ext.ZERO
        8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
    let e5 ←
      extension.Ext.Insts.CoreOpsArithSubExtExt.sub
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e4 e3
    let claim1 ← relations.Claim.push claim e5 moulin_core.field.Fp.ZERO
    ok (cont (iter1, claim1))

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::first]: loop 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.finish.Packed.first_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (claim : relations.Claim)
  (weight : extension.Ext moulin_core.field.Fp 8#usize)
  (step : extension.Ext moulin_core.field.Fp 8#usize) :
  Result relations.Claim
  := do
  loop
    (fun (iter1, claim1) => packed.finish.Packed.first_loop0.body i i1 s weight
      step iter1 claim1)
    (iter, claim)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::first]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.first
  (self : packed.Packed) (ch : channel.Channel)
  (r : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (packed.verify.Part × packed.Packed)
  := do
  let (r1, r2) ←
    core.mem.take relations.Relations.Insts.CoreDefaultDefault
      self.work.relations
  let claim ← relations.Relations.join r1 r r
  let i ← 2#usize * self.l.roots
  let i1 ← packed.layout.Layout.zeroed self.l 4#usize
  let i2 ← i + i1
  let i3 ← i2 + 1#usize
  let i4 ← lift (UScalar.cast .U64 i3)
  let weight ←
    extension.Ext.pow moulin_core.field.Fp.Insts.Moulin_coreFieldScalar r i4
  let i5 ← lift (UScalar.cast .U64 self.l.c)
  let step ←
    extension.Ext.pow moulin_core.field.Fp.Insts.Moulin_coreFieldScalar r i5
  let a ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar))) claim.z
  let e ← Array.index_usize a 0#usize
  let e1 ←
    extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let e2 ←
    extension.Ext.Insts.CoreOpsArithSubExtExt.sub
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1 e
  let claim1 ← relations.Claim.push claim e2 moulin_core.field.Fp.ONE
  let «at» ← relations.Claim.entries claim1
  let claim2 ←
    packed.finish.Packed.first_loop0 { start := 0#usize, «end» := self.l.c }
      self.l.c self.l.b self.mixed claim1 weight step
  let s ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let i6 ← group.Group.point ch.group ch.me
  let v ← packed.verify.unmixers self.l r self.sigma i6
  ok ({ claim := claim2, «at», wide := v },
    { self with work := { self.work with relations := r2 }, mixed := s })

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::fit]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.fit
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (dealt : Slice moulin_core.field.Fp)
  (given : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len dealt
  let i1 ← i - suite.D
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp)
      dealt { start := i1 }
  let given1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes given s
  let i2 := Slice.len dealt
  let i3 ← i2 - suite.D
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) dealt { «end» := i3 }
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) given1
  let s2 := alloc.vec.Vec.deref v
  open.fit_sum moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
    (extension.Ext.Insts.Moulin_coreFieldElement 8#usize
    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) r s1 s2

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::join]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.join
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    packed.Packed)
  := do
  let k1 ← Array.index_usize self.l.pieces 0#usize
  let r ← engine.coin e.ch landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← engine.coin_q e.ch landed 2#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let first ←
        packed.none (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)
      let second ←
        packed.none (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)
      let r2 ← engine.coin e.ch landed 1#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let e1 ←
          extension.Ext.ZERO
            8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        let b ←
          core.cmp.PartialEq.ne.trait_default
            (extension.Ext.Insts.CoreCmpPartialEqExt 8#usize
            moulin_core.field.Fp.Insts.CoreCmpPartialEqFp) val2 e1
        let r3 ← require b Abort.BadCoin
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let b1 ← channel.Channel.is_party e.ch
          let (l, w, s, s1, s2, s3, s4, s5, s6, c, s7, s8, r4, s9, v, o, e2,
            v1, v2, s10, s11, a, first1, second1) ←
            if b1
            then
              do
              let count ← relations.Relations.len self.work.relations
              let v3 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
                  self.work.plain
              let s12 := alloc.vec.Vec.deref v3
              let (s13, s14) ←
                core.mem.take
                  (moulin_core.secret.Secret.Insts.CoreDefaultDefault
                  (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes))
                  self.given
              let s15 ← packed.finish.Packed.fit val s12 s13
              let v4 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s15
              let s16 := alloc.vec.Vec.deref v4
              let s17 ←
                channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
                  s16
              massert (0#usize < 2#usize)
              let (s18, index_mut_back) ←
                Array.index_mut_usize self.fits 0#usize
              let a1 := index_mut_back s18
              let a2 ← Array.update a1 0#usize s17
              let (part, self1) ←
                packed.finish.Packed.first
                  { self with given := s14, sigma := val2, fits := a2 } 
                  e.ch val
              let first2 ← packed.verify.Part.products part self1.l.pieces
              let v5 ← alloc.vec.Vec.push self1.parts part
              let b2 ← packed.Packed.holds { self1 with parts := v5 }
              let (l1, w1, s19, s20, s21, s22, s23, s24, s25, c1, s26, s27, r5,
                s28, v6, o1, e3, v7, v8, s29, s30, a3, s31) ←
                if b2
                then
                  do
                  let v9 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
                      self1.kept
                  let s32 := alloc.vec.Vec.deref v9
                  let (s33, s34) ←
                    core.mem.take
                      (moulin_core.secret.Secret.Insts.CoreDefaultDefault
                      (alloc.vec.Vec.Insts.CoreDefaultDefault
                      moulin_core.field.Fp)
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes))
                      self1.given_kept
                  let s35 ← packed.finish.Packed.fit val s32 s33
                  let v10 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s35
                  let s36 := alloc.vec.Vec.deref v10
                  let s37 ←
                    channel.entry
                      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s36
                  massert (1#usize < 2#usize)
                  let (s38, index_mut_back1) ←
                    Array.index_mut_usize self1.fits 1#usize
                  let a4 := index_mut_back1 s38
                  let a5 ← Array.update a4 1#usize s37
                  let (s39, index_mut_back2) ← Array.index_mut_usize a5 1#usize
                  let s40 ←
                    lift (Array.to_slice
                      (Std.Array.empty moulin_core.field.Fq))
                  let v11 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)
                      self1.kept_q
                  let i ← Array.index_usize self1.l.counts 2#usize
                  let i1 ← i - suite.DQ
                  let s41 ←
                    alloc.vec.Vec.index
                      (core.slice.index.SliceIndexRangeToUsizeSlice
                      moulin_core.field.Fq) v11 { «end» := i1 }
                  let s42 ←
                    open.fit_sum
                      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
                      (extension.Ext.Insts.Moulin_coreFieldElement 16#usize
                      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar) val1
                      s40 s41
                  let v12 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s42
                  let s43 := alloc.vec.Vec.deref v12
                  let s44 ←
                    channel.entry
                      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s43
                  let v13 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      U8.Insts.ZeroizeDefaultIsZeroes) s44
                  let s45 := alloc.vec.Vec.deref v13
                  let s46 ←
                    moulin_core.secret.SecretVec.extend_from_slice
                      U8.Insts.ZeroizeDefaultIsZeroes s39 s45
                  let a6 := index_mut_back2 s46
                  let (part1, self2) ←
                    packed.finish.Packed.second
                      { self1 with given_kept := s34, parts := v5, fits := a6 }
                      val count
                  let v14 ← group.Group.dealers e.ch.group
                  let s47 := alloc.vec.Vec.deref v14
                  let b3 ← channel.Channel.among e.ch s47
                  let (self3, second2) ←
                    if b3
                    then
                      do
                      let second3 ←
                        packed.verify.Part.products part1 self2.l.pieces
                      ok (self2, second3)
                    else
                      do
                      let second3 ←
                        packed.none (extension.Ext.Insts.ZeroizeDefaultIsZeroes
                          8#usize
                          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)
                      ok (self2, second3)
                  let a7 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize
                      (zeroize.Zeroize.Blanket
                      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
                      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)))
                      part1.claim.z
                  let e4 ← Array.index_usize a7 0#usize
                  let (a8, deref_mut_back) ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize
                      (zeroize.Zeroize.Blanket
                      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
                      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)))
                      self3.z
                  let a9 ← Array.update a8 0#usize e4
                  let v15 ← alloc.vec.Vec.push self3.parts part1
                  let s48 := deref_mut_back a9
                  ok (self3.l, self3.work, self3.given, self3.kept,
                    self3.kept_q, self3.given_kept, self3.covers, self3.sums,
                    self3.mixed, self3.coins, self3.nonces, self3.tied,
                    self3.second, self3.correlations, self3.images,
                    self3.outputs, self3.sigma, v15, self3.folded, s48,
                    self3.h, self3.fits, second2)
                else
                  ok (self1.l, self1.work, self1.given, self1.kept,
                    self1.kept_q, self1.given_kept, self1.covers, self1.sums,
                    self1.mixed, self1.coins, self1.nonces, self1.tied,
                    self1.second, self1.correlations, self1.images,
                    self1.outputs, self1.sigma, v5, self1.folded, self1.z,
                    self1.h, self1.fits, second)
              ok (l1, w1, s19, s20, s21, s22, s23, s24, s25, c1, s26, s27, r5,
                s28, v6, o1, e3, v7, v8, s29, s30, a3, first2, s31)
            else
              ok (self.l, self.work, self.given, self.kept, self.kept_q,
                self.given_kept, self.covers, self.sums, self.mixed,
                self.coins, self.nonces, self.tied, self.second,
                self.correlations, self.images, self.outputs, val2, self.parts,
                self.folded, self.z, self.h, self.fits, first, second)
          let v3 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) first1
          let s12 := alloc.vec.Vec.deref v3
          let v4 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) second1
          let s13 := alloc.vec.Vec.deref v4
          let i ← 4#usize * suite.D
          let i1 ← 2#usize * k1
          let i2 ← i1 - 2#usize
          let p ←
            packed.finish.Packed.summed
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
                second := r4,
                correlations := s9,
                images := v,
                outputs := o,
                sigma := e2,
                parts := v1,
                folded := v2,
                z := s10,
                h := s11,
                fits := a
              } e s12 s13 i i2
          ok (core.result.Result.Ok p,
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
              second := r4,
              correlations := s9,
              images := v,
              outputs := o,
              sigma := e2,
              parts := v1,
              folded := v2,
              z := s10,
              h := s11,
              fits := a
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
              (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
              (core.convert.FromSame Abort) residual
          ok (r4, { self with sigma := val2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
            (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
            (core.convert.FromSame Abort) residual
        ok (r3, self)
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

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::made]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.made
  (self : packed.Packed) (e : prepare.Early)
  (clear : Slice moulin_core.field.Fp) (i : Std.Usize) :
  Result (Option prepare.Made)
  := do
  let s ← i % self.l.k
  let g ← i / self.l.k
  let i1 ← 2#usize * g
  let i2 ← self.l.k * 2#usize
  let i3 ← i2 * g
  let i4 ← i3 + s
  let f ← Slice.index_usize clear i4
  let i5 ← 2#usize * g
  let i6 ← i5 + 1#usize
  let i7 ← self.l.k * i6
  let i8 ← i7 + s
  let f1 ← Slice.index_usize clear i8
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ f, f1 ]))
  let i9 ← coins.first_one s1 0#usize 2#usize
  let c ← i1 + i9
  let i10 ← 2#usize * g
  let i11 ← i10 + 2#usize
  if c = i11
  then ok none
  else
    let i12 ← moulin_core.fips.LEN_K
    let i13 ← i12 * i
    let i14 ← i + 1#usize
    let i15 ← moulin_core.fips.LEN_K
    let i16 ← i15 * i14
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fq) self.images { start := i13, «end» := i16 }
    let v ←
      alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s2
    let s3 ← packed.Packed.nonce self i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.correlations
    let s4 := alloc.vec.Vec.deref v1
    let i17 ← moulin_core.ntt.N * i
    let s5 ← packed.finish.part s4 i17 moulin_core.ntt.N
    let v2 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s5
    let s6 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.tied
    let s7 := alloc.vec.Vec.deref v3
    let i18 ← packed.layout.Layout.shown self.l 11#usize
    let i19 ← i18 * s
    let i20 ← 2#usize * self.l.groups
    let i21 ← i19 + i20
    let i22 ← coins.TIED
    let i23 ← i22 * c
    let i24 ← i21 + i23
    let i25 ← coins.TIED
    let s8 ← packed.finish.part s7 i24 i25
    let v4 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s8
    let s9 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.kept_q
    let s10 := alloc.vec.Vec.deref v5
    let i26 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        e.audit.live i
    let i27 ← moulin_core.dist.COORDINATES * i26
    let s11 ← packed.finish.part s10 i27 moulin_core.dist.COORDINATES
    let v6 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s11
    let s12 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
    ok (some
      {
        image := v,
        told := (alloc.vec.Vec.new moulin_core.field.Fp),
        nonce := s3,
        correlation := s6,
        coin := s9,
        mask_q := s12
      })

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::tie]: loop body 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.finish.Packed.tie_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (clear : Slice moulin_core.field.Fp) (l : packed.layout.Layout)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s1)
  | some n =>
    let s2 ← n / count
    let j ← n % count
    let i ← 2#usize * l.groups
    let mask ←
      if j < i
      then ok moulin_core.field.Fp.ZERO
      else
        do
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
        let s3 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
        let i1 ← packed.layout.Layout.tied_of l s3 11#usize j
        let i2 ← packed.layout.Layout.tie_at l i1 s2
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v i2
    let i1 ← l.k * j
    let i2 ← i1 + s2
    let f ← Slice.index_usize clear i2
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add mask f
    let s3 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes s1 f1
    ok (cont (iter1, s3))

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::tie]: loop 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.finish.Packed.tie_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (clear : Slice moulin_core.field.Fp) (l : packed.layout.Layout)
  (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s2) => packed.finish.Packed.tie_loop.body s clear l count
      iter1 s2)
    (iter, s1)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::tie]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.tie
  (self : packed.Packed) (clear : Slice moulin_core.field.Fp) :
  Result packed.Packed
  := do
  let count ← packed.layout.Layout.shown self.l 11#usize
  let b ← packed.Packed.holds self
  let (l, l1, i) ←
    if b
    then do
         let i1 ← self.l.k * count
         ok (self.l, self.l, i1)
    else ok (self.l, self.l, 0#usize)
  let s ←
    packed.finish.Packed.tie_loop { start := 0#usize, «end» := i } self.kept
      self.tied clear l1 count
  ok { self with l, tied := s }

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::keep]: loop body 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.finish.Packed.keep_loop.body
  (l : packed.layout.Layout) (w : coins.Work)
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
  (v : alloc.vec.Vec moulin_core.field.Fq)
  (e : extension.Ext moulin_core.field.Fp 8#usize)
  (v1 : alloc.vec.Vec packed.verify.Part)
  (v2 : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
  (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize))
  (s10 : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s11 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (c1 : channel.Channel) (g : group.Group) (i : Std.Usize)
  (a1 : Array Std.Usize 2#usize) (i1 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (p1 : moulin_core.params.Params)
  (s12 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (d : rounding.Dithers) (a2 : rounding.Audit)
  (clear : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (o : prepare.Outputs) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prepare.Outputs)
    prepare.Outputs)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i2 =>
    let s13 := alloc.vec.Vec.deref clear
    let made ←
      packed.finish.Packed.made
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
        }
        {
          ch := c1,
          task :=
            {
              group := g,
              attempts := i,
              extra := a1,
              audits := i1,
              params := p,
              sealed := b,
              parts := v3
            },
          params := p1,
          seeds := s12,
          dithers := d,
          audit := a2
        } s13 i2
    let v4 ← alloc.vec.Vec.push o.attempts made
    ok (cont (iter1, { o with attempts := v4 }))

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::keep]: loop 0:
    Source: 'moulin/majority/src/packed/finish.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.finish.Packed.keep_loop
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
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (c1 : channel.Channel) (g : group.Group) (i : Std.Usize)
  (a1 : Array Std.Usize 2#usize) (i1 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (p1 : moulin_core.params.Params)
  (s12 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (d : rounding.Dithers) (a2 : rounding.Audit)
  (clear : alloc.vec.Vec moulin_core.field.Fp) :
  Result prepare.Outputs
  := do
  loop
    (fun (iter1, o1) => packed.finish.Packed.keep_loop.body l w s s1 s2 s3 s4
      s5 s6 c s7 s8 r s9 v e v1 v2 s10 s11 a c1 g i a1 i1 p b v3 p1 s12 d a2
      clear iter1 o1)
    (iter, o)

/-- [moulin_majority::packed::finish::{moulin_majority::packed::Packed}::keep]:
    Source: 'moulin/majority/src/packed/finish.rs' -/
def _root_.moulin_majority.packed.finish.Packed.keep
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    packed.Packed)
  := do
  let clear ←
    wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
      1#usize 0#usize
  let x ← Array.index_usize e.task.extra 0#usize
  let y ← Array.index_usize e.task.extra 1#usize
  let i ← 2#usize * self.l.groups
  let i1 ← i * self.l.k
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) clear { «end» := i1 }
  let b ← coins.are_bits s
  let r ← require b Abort.NoBit
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b1 ← channel.Channel.is_party e.ch
    let w ←
      if b1
      then
        do
        let i2 ← packed.layout.Layout.shown self.l 11#usize
        let v ←
          alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
            moulin_core.field.Fp.ZERO i2
        let s1 := alloc.vec.Vec.deref v
        let (_, r1) ← relations.Relations.land self.work.relations s1
        ok { self.work with relations := r1 }
      else ok self.work
    let s1 := alloc.vec.Vec.deref clear
    let self1 ← packed.finish.Packed.tie { self with work := w } s1
    let s2 ← packed.none moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
    let o ←
      packed.finish.Packed.keep_loop
        { start := 0#usize, «end» := e.task.attempts } self1.l self1.work
        self1.given self1.kept self1.kept_q self1.given_kept s2 self1.sums
        self1.mixed self1.coins self1.nonces self1.tied self1.second
        self1.correlations self1.images self1.outputs self1.sigma self1.parts
        self1.folded self1.z self1.h self1.fits e.ch e.task.group
        e.task.attempts e.task.extra e.task.audits e.task.params e.task.sealed
        e.task.parts e.params e.seeds e.dithers e.audit clear
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self1.kept
    let s3 := alloc.vec.Vec.deref v
    let i2 ← packed.layout.Layout.rest self.l true
    let s4 ← packed.finish.part s3 i2 moulin_core.dist.COORDINATES
    let v1 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s4
    let s5 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self1.kept
    let s6 := alloc.vec.Vec.deref v2
    let i3 ← Array.index_usize self.l.counts 1#usize
    let i4 ← i3 - suite.D
    let i5 ← i4 - x
    let s7 ← packed.finish.part s6 i5 x
    let v3 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s7
    let s8 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self1.kept_q
    let s9 := alloc.vec.Vec.deref v4
    let i6 ← moulin_core.dist.COORDINATES * self.l.candidates
    let s10 ← packed.finish.part s9 i6 y
    let v5 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s10
    let s11 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v5
    let s12 ←
      packed.finish.Packed.own
        {
          self1
            with
            covers := s2, outputs := { o with mask := s5, extra := (s8, s11) }
        } e 0#usize suite.D
    let points ←
      channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s12
    let s13 ←
      packed.finish.Packed.own
        {
          self1
            with
            covers := s2, outputs := { o with mask := s5, extra := (s8, s11) }
        } e suite.D suite.D
    let s14 ←
      channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s13
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s14
    let s15 := alloc.vec.Vec.deref v6
    let points1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes points s15
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self1.kept_q
    let s16 := alloc.vec.Vec.deref v7
    let i7 ← Array.index_usize self.l.counts 2#usize
    let i8 ← i7 - suite.DQ
    let s17 ← packed.finish.part s16 i8 suite.DQ
    let s18 ←
      channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s17
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s18
    let s19 := alloc.vec.Vec.deref v8
    let points2 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes points1 s19
    let v9 ← moulin_core.pack.Vector.values suite.D
    let v10 ← moulin_core.pack.Vector.values suite.D
    let v11 ← moulin_core.pack.Vector.values_q suite.DQ
    let s20 ← lift (Array.to_slice (Array.make 3#usize [ v9, v10, v11 ]))
    let f ← engine.coin_field e.ch s20
    let p ← channel.single f points2
    ok (core.result.Result.Ok p,
      {
        self1
          with
          covers := s2, outputs := { o with mask := s5, extra := (s8, s11) }
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, self)

end moulin_majority
