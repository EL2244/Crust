-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.AllocSrcVecMod
import Rust.MoulinMajority.Funs.Extension
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::relations::{impl core::default::Default for moulin_majority::relations::Relations}::default]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Relations.Insts.CoreDefaultDefault.default
  : Result relations.Relations := do
  let s ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s1 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  let s2 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s3 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (core.default.DefaultArray 1#usize core.default.DefaultU128)
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes))
  let s4 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s5 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  ok
    {
      x := s,
      y := s1,
      products := v,
      rest := s2,
      sum := s3,
      count := (core.default.DefaultU8.default),
      waiting := s4,
      masks := s5
    }

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::close]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Relations.close
  (self : relations.Relations) (v : moulin_core.field.Fp)
  (mask : moulin_core.field.Fp) :
  Result relations.Relations
  := do
  let a ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) self.sum
  let i ← Array.index_usize a 0#usize
  let f ← moulin_core.field.Fp.reduce_sum i
  let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f v
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 mask
  let s ←
    moulin_core.secret.SecretVec.push
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.waiting f2
  let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub v mask
  let s1 ←
    moulin_core.secret.SecretVec.push
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.rest f3
  let s2 ←
    moulin_core.secret.SecretVec.push
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.masks mask
  let v1 ← alloc.vec.Vec.push self.products self.count
  let (a1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) self.sum
  let a2 ← Array.update a1 0#usize 0#u128
  let s3 := deref_mut_back a2
  ok
    {
      self
        with
        products := v1,
        rest := s1,
        sum := s3,
        count := 0#u8,
        waiting := s,
        masks := s2
    }

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::product]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Relations.product
  (self : relations.Relations) (x : moulin_core.field.Fp)
  (y : moulin_core.field.Fp) :
  Result relations.Relations
  := do
  let s ←
    moulin_core.secret.SecretVec.push
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.x x
  let s1 ←
    moulin_core.secret.SecretVec.push
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.y y
  let a ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) self.sum
  let i ← Array.index_usize a 0#usize
  let i1 ← moulin_core.field.Fp.times x y
  let i2 ← lift (core.num.U128.wrapping_add i i1)
  let (a1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) self.sum
  let a2 ← Array.update a1 0#usize i2
  let i3 ← self.count + 1#u8
  let s2 := deref_mut_back a2
  ok { self with x := s, y := s1, sum := s2, count := i3 }

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::land]: loop body 0:
    Source: 'moulin/majority/src/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.relations.Relations.land_loop.body
  (back : Slice moulin_core.field.Fp) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some j =>
    let f ← Slice.index_usize back j
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i ← first + j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← first + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 j
    let f4 ← Slice.index_usize back j
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f3 f4
    let (v3, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 j
    let v4 := index_mut_back1 f5
    let out1 := deref_mut_back1 v4
    let v5 := index_mut_back f2
    let s1 := deref_mut_back v5
    ok (cont (iter1, s1, out1))

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::land]: loop 0:
    Source: 'moulin/majority/src/relations.rs' -/
@[rust_loop]
def _root_.moulin_majority.relations.Relations.land_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (back : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (first : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, s1, out1) => relations.Relations.land_loop.body back first
      iter1 s1 out1)
    (iter, s, out)

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::land]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Relations.land
  (self : relations.Relations) (back : Slice moulin_core.field.Fp) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    relations.Relations)
  := do
  let (out, s) ←
    core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) self.masks
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.rest
  let i := alloc.vec.Vec.len v
  let i1 := Slice.len back
  let first ← i - i1
  let i2 := Slice.len back
  let (s1, out1) ←
    relations.Relations.land_loop { start := 0#usize, «end» := i2 } self.rest
      back out first
  ok (out1, { self with rest := s1, masks := s })

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::waiting]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Relations.impl.waiting
  (self : relations.Relations) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    relations.Relations)
  := do
  let (s, s1) ←
    core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) self.waiting
  ok (s, { self with waiting := s1 })

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::with_room]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Relations.with_room
  (products : Std.Usize) : Result relations.Relations := do
  let relations1 ← relations.Relations.Insts.CoreDefaultDefault.default
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp products
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let v1 := alloc.vec.Vec.with_capacity moulin_core.field.Fp products
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 := alloc.vec.Vec.with_capacity moulin_core.field.Fp products
  let s2 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  ok { relations1 with x := s, y := s1, rest := s2 }

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::read]: loop body 0:
    Source: 'moulin/majority/src/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.relations.Claim.read_loop.body
  (v : alloc.vec.Vec Std.U8)
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize) (i : Std.Usize)
  (i1 : Std.Usize) (e : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (ControlFlow (Std.Usize × Std.Usize × (extension.Ext
    moulin_core.field.Fp 8#usize)) (Std.Usize × Std.Usize × (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  if i1 = 0#usize
  then
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i3 ← lift (UScalar.cast .Usize i2)
    let e1 ←
      extension.Ext.under moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e
        step
    let i4 ← i + 1#usize
    ok (cont (i4, i3, e1))
  else ok (done (i, i1, e))

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::read]: loop 0:
    Source: 'moulin/majority/src/relations.rs' -/
@[rust_loop]
def _root_.moulin_majority.relations.Claim.read_loop
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize)
  (e : extension.Ext moulin_core.field.Fp 8#usize)
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize) :
  Result (Std.Usize × Std.Usize × (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (i2, i3, e1) => relations.Claim.read_loop.body v step i2 i3 e1)
    (i, i1, e)

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::read]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Claim.read
  (self : relations.Claim) («at» : relations.Reader)
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize) :
  Result (((extension.Ext moulin_core.field.Fp 8#usize) × moulin_core.field.Fp
    × moulin_core.field.Fp) × relations.Reader)
  := do
  let i ← «at».place + 1#usize
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.y
  let i1 := alloc.vec.Vec.len v
  if «at».place >= i1
  then
    let e ←
      extension.Ext.ZERO
        8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
    ok ((e, moulin_core.field.Fp.ZERO, moulin_core.field.Fp.ZERO),
      { «at» with place := i })
  else
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.x
    let i2 := alloc.vec.Vec.len v1
    if «at».place >= i2
    then
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) self.tail
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.x
      let i3 := alloc.vec.Vec.len v3
      let i4 ← «at».place - i3
      let e ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext moulin_core.field.Fp 8#usize)) v2 i4
      let e1 ←
        extension.Ext.Insts.CoreOpsArithMulExtExt.mul
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar «at».scale e
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.y
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v4 «at».place
      ok ((e1, moulin_core.field.Fp.ONE, f), { «at» with place := i })
    else
      let (i3, i4, e) ←
        relations.Claim.read_loop self.products «at».relation «at».left
          «at».weight step
      let i5 ← i4 - 1#usize
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.x
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v2 «at».place
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.y
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v3 «at».place
      ok ((e, f, f1),
        { «at» with place := i, relation := i3, left := i5, weight := e })

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::readers]: loop body 1:
    Source: 'moulin/majority/src/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.relations.Claim.readers_loop0_loop0.body
  (self : relations.Claim) (place : Std.Usize) (relation : Std.Usize)
  («end» : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (relations.Claim × Std.Usize ×
    Std.Usize))
  := do
  if «end» <= place
  then
    let i := alloc.vec.Vec.len self.products
    if relation < i
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          self.products relation
      let i2 ← lift (UScalar.cast .Usize i1)
      let end1 ← «end» + i2
      let relation1 ← relation + 1#usize
      ok (cont (relation1, end1))
    else ok (done (self, relation, «end»))
  else ok (done (self, relation, «end»))

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::readers]: loop 1:
    Source: 'moulin/majority/src/relations.rs' -/
@[rust_loop]
def _root_.moulin_majority.relations.Claim.readers_loop0_loop0
  (self : relations.Claim) (relation : Std.Usize) («end» : Std.Usize)
  (place : Std.Usize) :
  Result (relations.Claim × Std.Usize × Std.Usize)
  := do
  loop
    (fun (relation1, end1) => relations.Claim.readers_loop0_loop0.body self
      place relation1 end1)
    (relation, «end»)

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::readers]: loop body 0:
    Source: 'moulin/majority/src/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.relations.Claim.readers_loop0.body
  (start : Std.Usize) (stride : Std.Usize)
  (scales : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (iter : core.ops.range.Range Std.Usize) (self : relations.Claim)
  (out : alloc.vec.Vec relations.Reader) (relation : Std.Usize)
  («end» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relations.Claim ×
    (alloc.vec.Vec relations.Reader) × Std.Usize × Std.Usize) (alloc.vec.Vec
    relations.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← stride * j
    let place ← start + i
    let (self1, relation1, end1) ←
      relations.Claim.readers_loop0_loop0 self relation «end» place
    let scale ← Slice.index_usize scales j
    let (self2, inside, weight) ←
      if place < end1
      then
        do
        let e ←
          extension.Ext.Insts.CoreOpsArithMulExtExt.mul
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar scale self1.first
        let i1 ← lift (UScalar.cast .U64 relation1)
        let i2 ← i1 - 1#u64
        let e1 ←
          extension.Ext.pow moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
            self1.r i2
        let weight1 ←
          extension.Ext.Insts.CoreOpsArithMulExtExt.mul
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e1
        ok (self1, true, weight1)
      else
        do
        let weight1 ←
          extension.Ext.ZERO
            8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        ok (self1, false, weight1)
    if inside
    then
      let i1 ← end1 - place
      let out1 ←
        alloc.vec.Vec.push out
          ({ place, relation := relation1, left := i1, weight, scale } :
          relations.Reader)
      ok (cont (iter1, self2, out1, relation1, end1))
    else
      let out1 ←
        alloc.vec.Vec.push out
          ({ place, relation := relation1, left := 0#usize, weight, scale } :
          relations.Reader)
      ok (cont (iter1, self2, out1, relation1, end1))

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::readers]: loop 0:
    Source: 'moulin/majority/src/relations.rs' -/
@[rust_loop]
def _root_.moulin_majority.relations.Claim.readers_loop0
  (iter : core.ops.range.Range Std.Usize) (self : relations.Claim)
  (start : Std.Usize) (stride : Std.Usize)
  (scales : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (out : alloc.vec.Vec relations.Reader) (relation : Std.Usize)
  («end» : Std.Usize) :
  Result (alloc.vec.Vec relations.Reader)
  := do
  loop
    (fun (iter1, self1, out1, relation1, end1) =>
      relations.Claim.readers_loop0.body start stride scales iter1 self1 out1
      relation1 end1)
    (iter, self, out, relation, «end»)

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::readers]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Claim.readers
  (self : relations.Claim) (start : Std.Usize) (stride : Std.Usize)
  (scales : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (alloc.vec.Vec relations.Reader)
  := do
  let i := Slice.len scales
  let out := alloc.vec.Vec.with_capacity relations.Reader i
  let i1 := Slice.len scales
  relations.Claim.readers_loop0 { start := 0#usize, «end» := i1 } self start
    stride scales out 0#usize 0#usize

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::step]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Claim.step
  (self : relations.Claim) :
  Result (Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  := do
  extension.Ext.matrix moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.r

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::entries]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Claim.entries (self : relations.Claim) : Result Std.Usize := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.y
  ok (alloc.vec.Vec.len v)

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::join]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Relations.join
  (self : relations.Relations)
  (first : extension.Ext moulin_core.field.Fp 8#usize)
  (r : extension.Ext moulin_core.field.Fp 8#usize) :
  Result relations.Claim
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.rest
  let b ← alloc.vec.Vec.is_empty Global v
  let head ←
    if b
    then ok moulin_core.field.Fp.ZERO
    else
      do
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.rest
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 0#usize
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.rest
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.rest
  let b1 ← alloc.vec.Vec.is_empty Global v2
  let i ← if b1
          then ok 0#usize
          else ok 1#usize
  let tail ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) v1 { start := i }
  let e ←
    extension.Ext.of 8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      head
  let s ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
  let e1 ←
    moulin_core.field.weigh moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      (extension.Ext.Insts.Moulin_coreFieldElement 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) r tail s
  let e2 ←
    extension.Ext.Insts.CoreOpsArithAddExtExt.add
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e1
  let e3 ←
    extension.Ext.Insts.CoreOpsArithMulExtExt.mul
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar first e2
  let z ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize
      (zeroize.Zeroize.Blanket (extension.Ext.Insts.ZeroizeDefaultIsZeroes
      8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)))
      (Array.make 1#usize [ e3 ])
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) (alloc.vec.Vec.new
      (extension.Ext moulin_core.field.Fp 8#usize))
  ok
    {
      x := self.x,
      y := self.y,
      products := self.products,
      first,
      r,
      tail := s1,
      z
    }

/-- Trait implementation: [moulin_majority::relations::{impl core::default::Default for moulin_majority::relations::Relations}]
    Source: 'moulin/majority/src/relations.rs' -/
@[reducible]
def _root_.moulin_majority.relations.Relations.Insts.CoreDefaultDefault : core.default.Default
  relations.Relations := {
  default := relations.Relations.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::len]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Relations.len
  (self : relations.Relations) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.products)

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::push]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Claim.push
  (self : relations.Claim) (x : extension.Ext moulin_core.field.Fp 8#usize)
  (y : moulin_core.field.Fp) :
  Result relations.Claim
  := do
  let s ←
    moulin_core.secret.SecretVec.push
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) self.tail x
  let s1 ←
    moulin_core.secret.SecretVec.push
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.y y
  ok { self with y := s1, tail := s }

/-- [moulin_majority::relations::{moulin_majority::relations::Claim}::empty]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Claim.empty : Result relations.Claim := do
  let r ← relations.Relations.Insts.CoreDefaultDefault.default
  let e ←
    extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let e1 ←
    extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  relations.Relations.join r e e1

/-- [moulin_majority::relations::{moulin_majority::relations::Relations}::is_empty]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Relations.is_empty
  (self : relations.Relations) : Result Bool := do
  alloc.vec.Vec.is_empty Global self.products

/-- [moulin_majority::relations::{impl core::clone::Clone for moulin_majority::relations::Reader}::clone]:
    Source: 'moulin/majority/src/relations.rs' -/
def _root_.moulin_majority.relations.Reader.Insts.CoreCloneClone.clone
  (self : relations.Reader) : Result relations.Reader := do
  ok self

/-- Trait implementation: [moulin_majority::relations::{impl core::clone::Clone for moulin_majority::relations::Reader}]
    Source: 'moulin/majority/src/relations.rs' -/
@[reducible]
def _root_.moulin_majority.relations.Reader.Insts.CoreCloneClone : core.clone.Clone relations.Reader
  := {
  clone := relations.Reader.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::relations::{impl core::marker::Copy for moulin_majority::relations::Reader}]
    Source: 'moulin/majority/src/relations.rs' -/
@[reducible]
def _root_.moulin_majority.relations.Reader.Insts.CoreMarkerCopy : core.marker.Copy relations.Reader
  := {
  cloneInst := relations.Reader.Insts.CoreCloneClone
}

end moulin_majority
