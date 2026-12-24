-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Coins
import Rust.MoulinMajority.Funs.Engine
import Rust.MoulinMajority.Funs.Lib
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

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::outputs]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.impl.outputs
  (self : plain.Plain) : Result prepare.Outputs := do
  ok self.outputs

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::candidate]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.candidate
  {F : Type} (all : Slice F) (c : Std.Usize) : Result (Slice F) := do
  let b ← core.slice.Slice.is_empty all
  if b
  then ok all
  else
    let i ← moulin_core.dist.COORDINATES * c
    let i1 ← c + 1#usize
    let i2 ← moulin_core.dist.COORDINATES * i1
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice F)
      all { start := i, «end» := i2 }

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::keep]: loop body 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.keep_loop.body
  (e : prepare.Early) (v : alloc.vec.Vec moulin_core.field.Fq)
  (v1 : alloc.vec.Vec moulin_core.field.Fp)
  (v2 : alloc.vec.Vec moulin_core.field.Fp) (a : rounding.Audit)
  (opened : alloc.vec.Vec moulin_core.field.Fp) (s : engine.Sizes)
  (a1 : Array ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))) 2#usize)
  (w : coins.Work)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (i : Std.Usize) (o : Option relations.Claim)
  (a2 : Array (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) 2#usize)
  (s4 : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a3 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (Option prepare.Made)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option prepare.Made))) (alloc.vec.Vec (Option prepare.Made)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done v3)
  | some i1 =>
    let s6 := alloc.vec.Vec.deref opened
    let i2 ← 2#usize * i1
    let i3 ← 2#usize * i1
    let i4 ← i3 + 2#usize
    let c ← coins.first_one s6 i2 i4
    let live ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        a.live i1
    let s7 := alloc.vec.Vec.deref v1
    let s8 ← plain.Plain.candidate s7 i1
    let told ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s8
    let i5 ← 2#usize * i1
    let i6 ← i5 + 2#usize
    if c = i6
    then let v4 ← alloc.vec.Vec.push v3 none
         ok (cont (iter1, v4))
    else
      let i7 ← moulin_core.fips.LEN_K
      let i8 ← i7 * i1
      let i9 ← i1 + 1#usize
      let i10 ← moulin_core.fips.LEN_K
      let i11 ← i10 * i9
      let s9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fq) v { start := i8, «end» := i11 }
      let v4 ←
        alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s9
      let i12 ← moulin_core.dist.COORDINATES * live
      let s10 := alloc.vec.Vec.deref told
      let s11 ←
        engine.Engine.unmasked
          {
            sizes := s,
            own := a1,
            work := w,
            plain_q := s1,
            kept := (s2, s3),
            next_kept := i,
            claim := o,
            folded := a2,
            z := s4,
            h := s5,
            fits := a3
          } i12 s10
      let i13 ← moulin_core.ntt.N * i1
      let i14 ← first + i13
      let i15 ← moulin_core.ntt.N * i1
      let i16 ← i1 + 1#usize
      let i17 ← moulin_core.ntt.N * i16
      let s12 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) v2 { start := i15, «end» := i17 }
      let s13 ←
        engine.Engine.unmasked
          {
            sizes := s,
            own := a1,
            work := w,
            plain_q := s1,
            kept := (s2, s3),
            next_kept := i,
            claim := o,
            folded := a2,
            z := s4,
            h := s5,
            fits := a3
          } i14 s12
      let i18 ← moulin_core.ntt.N * e.task.attempts
      let i19 ← first + i18
      let i20 ← coins.TIED
      let i21 ← i20 * c
      let i22 ← i19 + i21
      let i23 ← 2#usize * e.task.attempts
      let i24 ← coins.TIED
      let i25 ← i24 * c
      let i26 ← i23 + i25
      let i27 ← 2#usize * e.task.attempts
      let i28 ← c + 1#usize
      let i29 ← coins.TIED
      let i30 ← i29 * i28
      let i31 ← i27 + i30
      let s14 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) opened { start := i26, «end» := i31 }
      let s15 ←
        engine.Engine.unmasked
          {
            sizes := s,
            own := a1,
            work := w,
            plain_q := s1,
            kept := (s2, s3),
            next_kept := i,
            claim := o,
            folded := a2,
            z := s4,
            h := s5,
            fits := a3
          } i22 s14
      let v5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s3
      let s16 := alloc.vec.Vec.deref v5
      let s17 ← plain.Plain.candidate s16 live
      let v6 ←
        alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s17
      let s18 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
      let v7 ←
        alloc.vec.Vec.push v3 (some
          ({
             image := v4,
             told,
             nonce := s11,
             correlation := s13,
             coin := s15,
             mask_q := s18
           } : prepare.Made))
      ok (cont (iter1, v7))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::keep]: loop 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.keep_loop
  (e : prepare.Early) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fq)
  (v1 : alloc.vec.Vec moulin_core.field.Fp)
  (v2 : alloc.vec.Vec moulin_core.field.Fp)
  (v3 : alloc.vec.Vec (Option prepare.Made)) (a : rounding.Audit)
  (opened : alloc.vec.Vec moulin_core.field.Fp) (s : engine.Sizes)
  (a1 : Array ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))) 2#usize)
  (w : coins.Work)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (i : Std.Usize) (o : Option relations.Claim)
  (a2 : Array (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) 2#usize)
  (s4 : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
  8#usize) 1#usize))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a3 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (first : Std.Usize) :
  Result (alloc.vec.Vec (Option prepare.Made))
  := do
  loop
    (fun (iter1, v4) => plain.Plain.keep_loop.body e v v1 v2 a opened s a1 w s1
      s2 s3 i o a2 s4 s5 a3 first iter1 v4)
    (iter, v3)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::keep]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.keep
  (self : plain.Plain) (e : prepare.Early) (landed : wire.Landed) :
  Result ((core.result.Result Unit Abort) × plain.Plain)
  := do
  let opened ←
    wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
      0#usize 0#usize
  let i ← 2#usize * e.task.attempts
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) opened { «end» := i }
  let b ← coins.are_bits s
  let r ← require b Abort.NoBit
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 := alloc.vec.Vec.deref opened
    let (_, engine1) ← engine.Engine.land self.engine s1
    let i1 ← 2#usize * e.task.attempts
    let i2 ← i1 + 1#usize
    let first ← i2 * moulin_core.dist.COORDINATES
    let (s2, s3) := engine1.kept
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
    let s4 := alloc.vec.Vec.deref v
    let i3 ← 2#usize * e.task.attempts
    let s5 ← plain.Plain.candidate s4 i3
    let v1 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s5
    let s6 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
    let b1 ← alloc.vec.Vec.is_empty Global v2
    let p ←
      if b1
      then ok self.outputs.extra
      else
        do
        let i4 ← 6130#usize * e.task.attempts
        let p1 ← i4 + moulin_core.dist.COORDINATES
        let i5 ← 2#usize * moulin_core.dist.COORDINATES
        let q ← i5 * e.task.attempts
        let x ← Array.index_usize e.task.extra 0#usize
        let y ← Array.index_usize e.task.extra 1#usize
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
        let i6 ← p1 + x
        let s7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            moulin_core.field.Fp) v3 { start := p1, «end» := i6 }
        let v4 ←
          alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s7
        let s8 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
        let v5 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s3
        let i7 ← q + y
        let s9 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            moulin_core.field.Fq) v5 { start := q, «end» := i7 }
        let v6 ←
          alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s9
        let s10 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
        ok (s8, s10)
    let v3 ←
      plain.Plain.keep_loop e { start := 0#usize, «end» := e.task.attempts }
        self.images self.nonces self.correlations self.outputs.attempts 
        e.audit opened engine1.sizes engine1.own engine1.work engine1.plain_q
        s2 s3 engine1.next_kept engine1.claim engine1.folded engine1.z
        engine1.h engine1.fits first
    ok (core.result.Result.Ok (),
      {
        self
          with
          engine := engine1,
          outputs := { mask := s6, attempts := v3, extra := p }
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::tie]: loop body 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.tie_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : plain.Plain) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × plain.Plain)
    plain.Plain)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let f ← coins.Coins.in_range self.coins c
    let r ←
      relations.Relations.close self.engine.work.relations f
        moulin_core.field.Fp.ZERO
    ok (cont (iter1,
      {
        self
          with
          engine :=
            { self.engine with work := { self.engine.work with relations := r }
            }
      }))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::tie]: loop 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.tie_loop0
  (iter : core.ops.range.Range Std.Usize) (self : plain.Plain) :
  Result plain.Plain
  := do
  loop
    (fun (iter1, self1) => plain.Plain.tie_loop0.body iter1 self1)
    (iter, self)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::tie]: loop body 2:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.tie_loop1_loop0.body
  (tied : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (e : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some j =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) tied
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let e1 ← engine.Engine.tie e f
    ok (cont (iter1, e1))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::tie]: loop 2:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.tie_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (e : engine.Engine)
  (tied : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result engine.Engine
  := do
  loop
    (fun (iter1, e1) => plain.Plain.tie_loop1_loop0.body tied iter1 e1)
    (iter, e)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::tie]: loop body 1:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.tie_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : plain.Plain) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × plain.Plain)
    plain.Plain)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let tied ← coins.Coins.tied self.coins c
    let i ← coins.TIED
    let e ←
      plain.Plain.tie_loop1_loop0 { start := 0#usize, «end» := i } self.engine
        tied
    ok (cont (iter1, { self with engine := e }))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::tie]: loop 1:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.tie_loop1
  (iter : core.ops.range.Range Std.Usize) (self : plain.Plain) :
  Result plain.Plain
  := do
  loop
    (fun (iter1, self1) => plain.Plain.tie_loop1.body iter1 self1)
    (iter, self)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::tie]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.tie
  (self : plain.Plain) (k : Std.Usize) : Result plain.Plain := do
  let i ← 2#usize * k
  let self1 ← plain.Plain.tie_loop0 { start := 0#usize, «end» := i } self
  let i1 ← 2#usize * k
  let self2 ← plain.Plain.tie_loop1 { start := 0#usize, «end» := i1 } self1
  let c ← coins.Coins.Insts.CoreDefaultDefault.default
  ok { self2 with coins := c }

/-- [moulin_majority::plain::correlation]: loop body 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.correlation_loop.body
  (params : moulin_core.params.Params) (nonce : Slice moulin_core.field.Fp)
  (mask : Slice moulin_core.field.Fp) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (relations1 : relations.Relations) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relations.Relations)
    relations.Relations)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done relations1)
  | some b =>
    let i ← moulin_core.params.Params.scale params b
    let f ← moulin_core.field.Fp.from_i64 i
    let i1 ← moulin_core.ntt.N * b
    let i2 ← i1 + k
    let f1 ← Slice.index_usize nonce i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i3 ← moulin_core.ntt.N * b
    let i4 ← i3 + moulin_core.ntt.N
    let i5 ← i4 - 1#usize
    let i6 ← i5 - k
    let f3 ← Slice.index_usize mask i6
    let relations2 ← relations.Relations.product relations1 f2 f3
    ok (cont (iter1, relations2))

/-- [moulin_majority::plain::correlation]: loop 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.correlation_loop
  (iter : core.ops.range.Range Std.Usize) (relations1 : relations.Relations)
  (params : moulin_core.params.Params) (nonce : Slice moulin_core.field.Fp)
  (mask : Slice moulin_core.field.Fp) (k : Std.Usize) :
  Result relations.Relations
  := do
  loop
    (fun (iter1, relations2) => plain.correlation_loop.body params nonce mask k
      iter1 relations2)
    (iter, relations1)

/-- [moulin_majority::plain::correlation]:
    Source: 'moulin/majority/src/plain.rs' -/
@[reducible]
def _root_.moulin_majority.plain.correlation
  (relations1 : relations.Relations) (params : moulin_core.params.Params)
  (nonce : Slice moulin_core.field.Fp) (mask : Slice moulin_core.field.Fp)
  (k : Std.Usize) :
  Result relations.Relations
  := do
  plain.correlation_loop
    { start := 0#usize, «end» := moulin_core.params.POLYNOMIALS } relations1
    params nonce mask k

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::correlate]: loop body 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.correlate_loop.body
  (p : moulin_core.params.Params)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (e : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some n =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
    let s := alloc.vec.Vec.deref v
    let i ← n / moulin_core.ntt.N
    let s1 ← plain.Plain.candidate s i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mask
    let s2 := alloc.vec.Vec.deref v1
    let i1 ← n % moulin_core.ntt.N
    let r ← plain.correlation e.work.relations p s1 s2 i1
    let e1 ←
      engine.Engine.tie { e with work := { e.work with relations := r } }
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, e1))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::correlate]: loop 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.correlate_loop
  (iter : core.ops.range.Range Std.Usize) (e : engine.Engine)
  (p : moulin_core.params.Params)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result engine.Engine
  := do
  loop
    (fun (iter1, e1) => plain.Plain.correlate_loop.body p mask slots iter1 e1)
    (iter, e)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::correlate]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.correlate
  (self : plain.Plain) (e : prepare.Early)
  (nonces : Slice moulin_core.field.Fp) :
  Result plain.Plain
  := do
  let (s, _) := self.engine.kept
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  let i ← 2#usize * e.task.attempts
  let s2 ← plain.Plain.candidate s1 i
  let v1 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s2
  let mask ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone nonces
  let slots ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let (v3, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mask
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s4 ← moulin_core.ntt.forward_each s3
  let (v4, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
  let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
  let s6 ← moulin_core.ntt.forward_each s5
  let i1 := Slice.len nonces
  let i2 ← i1 / moulin_core.dist.COORDINATES
  let i3 ← moulin_core.ntt.N * i2
  let v5 := deref_mut_back3 s6
  let slots1 := deref_mut_back2 v5
  let v6 := deref_mut_back1 s4
  let mask1 := deref_mut_back v6
  let e1 ←
    plain.Plain.correlate_loop { start := 0#usize, «end» := i3 } self.engine
      e.params mask1 slots1
  ok { self with engine := e1 }

/-- [moulin_majority::plain::half_sum]: loop body 1:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.half_sum_loop0_loop0.body
  (signs : Slice moulin_core.field.Fp) (i : Std.Usize)
  (weight : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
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
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v g
    let i1 ← moulin_core.dist.BLOCK
    let i2 ← i1 * i
    let i3 ← i2 + g
    let f1 ← Slice.index_usize signs i3
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f2
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 g
    let v2 := index_mut_back f3
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [moulin_majority::plain::half_sum]: loop 1:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.half_sum_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (signs : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i : Std.Usize) (weight : moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => plain.half_sum_loop0_loop0.body signs i weight iter1
      out1)
    (iter, out)

/-- [moulin_majority::plain::half_sum]: loop body 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.half_sum_loop0.body
  (signs : Slice moulin_core.field.Fp) (weights : Array Std.I64 14#usize)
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
  | some i =>
    let i1 ← Array.index_usize weights i
    let f ← moulin_core.field.Fp.from_i64 i1
    let f1 ← engine.HALF
    let weight ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f
    let i2 ← moulin_core.dist.BLOCK
    let out1 ←
      plain.half_sum_loop0_loop0 { start := 0#usize, «end» := i2 } signs out i
        weight
    ok (cont (iter1, out1))

/-- [moulin_majority::plain::half_sum]: loop 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.half_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (signs : Slice moulin_core.field.Fp)
  (weights : Array Std.I64 14#usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => plain.half_sum_loop0.body signs weights iter1 out1)
    (iter, out)

/-- [moulin_majority::plain::half_sum]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.half_sum
  (signs : Slice moulin_core.field.Fp) (weights : Array Std.I64 14#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← moulin_core.dist.BLOCK
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  plain.half_sum_loop0 { start := 0#usize, «end» := moulin_core.dist.SIGNS }
    signs weights out

/-- [moulin_majority::plain::RUNS]
    Source: 'moulin/majority/src/plain.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.plain.RUNS : Result Std.Usize := do
  let i ← moulin_core.dist.SIGNS + moulin_core.dist.BITS
  i + 1#usize

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::nonces]: loop body 1:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.impl.nonces_loop0_loop0.body
  (products : Slice moulin_core.field.Fp) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (mixed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mixed)
  | some g =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mixed
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v g
    let i ← moulin_core.dist.BLOCK
    let i1 ← i * b
    let i2 ← i1 + g
    let f1 ← Slice.index_usize products i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mixed
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 g
    let v2 := index_mut_back f2
    let mixed1 := deref_mut_back v2
    ok (cont (iter1, mixed1))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::nonces]: loop 1:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.impl.nonces_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (products : Slice moulin_core.field.Fp) (b : Std.Usize)
  (mixed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, mixed1) => plain.Plain.impl.nonces_loop0_loop0.body products b
      iter1 mixed1)
    (iter, mixed)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::nonces]: loop body 2:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.impl.nonces_loop0_loop1.body
  (e : prepare.Early) (b : Std.Usize) (signs : Slice moulin_core.field.Fp)
  (mixed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (e1 : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    (engine.Engine × prepare.Early))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e1, e))
  | some g =>
    let (s, _) := e1.kept
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i ← moulin_core.dist.ATTEMPTS
    let i1 ← i * b
    let i2 ← g / moulin_core.dist.COORDINATES
    let i3 ← i1 + i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        e.audit.live i3
    let i5 ← moulin_core.dist.COORDINATES * i4
    let i6 ← g % moulin_core.dist.COORDINATES
    let i7 ← i5 + i6
    let mask ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i7
    let i8 ← plain.RUNS
    let i9 ← i8 - 1#usize
    let i10 ← moulin_core.dist.BLOCK
    let i11 ← i10 * i9
    let i12 ← i11 + g
    let f ← Slice.index_usize signs i12
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mixed
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 g
    let r ← relations.Relations.product e1.work.relations f f1
    let r1 ← relations.Relations.close r moulin_core.field.Fp.ZERO mask
    ok (cont (iter1, { e1 with work := { e1.work with relations := r1 } }))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::nonces]: loop 2:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.impl.nonces_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (e : engine.Engine)
  (e1 : prepare.Early) (b : Std.Usize) (signs : Slice moulin_core.field.Fp)
  (mixed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (engine.Engine × prepare.Early)
  := do
  loop
    (fun (iter1, e2) => plain.Plain.impl.nonces_loop0_loop1.body e1 b signs
      mixed iter1 e2)
    (iter, e)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::nonces]: loop body 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.impl.nonces_loop0.body
  (products : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (self : plain.Plain)
  (e : prepare.Early) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × plain.Plain ×
    prepare.Early) plain.Plain)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some b =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.signs
    let i ← plain.RUNS
    let i1 ← moulin_core.dist.BLOCK
    let i2 ← i * i1
    let i3 ← i2 * b
    let i4 ← plain.RUNS
    let i5 ← moulin_core.dist.BLOCK
    let i6 ← i4 * i5
    let i7 ← b + 1#usize
    let i8 ← i6 * i7
    let signs ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i3, «end» := i8 }
    let mixed ← plain.half_sum signs moulin_core.dist.M
    let i9 ← moulin_core.dist.BLOCK
    let mixed1 ←
      plain.Plain.impl.nonces_loop0_loop0 { start := 0#usize, «end» := i9 }
        products b mixed
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mixed1
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s1 ← moulin_core.hadamard.on_blocks s
    let i10 ← moulin_core.dist.BLOCK
    let v2 := deref_mut_back1 s1
    let mixed2 := deref_mut_back v2
    let (e1, e2) ←
      plain.Plain.impl.nonces_loop0_loop1 { start := 0#usize, «end» := i10 }
        self.engine e b signs mixed2
    ok (cont (iter1, { self with engine := e1 }, e2))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::nonces]: loop 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.impl.nonces_loop0
  (iter : core.ops.range.Range Std.Usize) (self : plain.Plain)
  (e : prepare.Early) (products : Slice moulin_core.field.Fp) :
  Result plain.Plain
  := do
  loop
    (fun (iter1, self1, e1) => plain.Plain.impl.nonces_loop0.body products
      iter1 self1 e1)
    (iter, self, e)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::nonces]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.impl.nonces
  (self : plain.Plain) (e : prepare.Early)
  (products : Slice moulin_core.field.Fp) :
  Result plain.Plain
  := do
  let i := Slice.len products
  let i1 ← moulin_core.dist.BLOCK
  let i2 ← i / i1
  let self1 ←
    plain.Plain.impl.nonces_loop0 { start := 0#usize, «end» := i2 } self e
      products
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  ok { self1 with signs := s }

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::program]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.program
  (self : plain.Plain) (e : prepare.Early) (landed : wire.Landed) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × plain.Plain)
  := do
  let step ← e.ch.round - 5#usize
  let opened ←
    wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
      0#usize 0#usize
  let i := alloc.vec.Vec.len opened
  let i1 ← Array.index_usize coins.STEPS step
  let i2 ← i1 * e.task.attempts
  let lead ← i - i2
  let s := alloc.vec.Vec.deref opened
  let (out, e1) ← engine.Engine.land self.engine s
  let (e2, v, v1, v2) ←
    if step = 0#usize
    then
      do
      let v3 ←
        wire.Landed.values moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
          landed 3#usize 0#usize
      ok (e1, v3, self.nonces, self.correlations)
    else
      do
      let (e3, v3, v4) ←
        if step = 1#usize
        then
          do
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              moulin_core.field.Fp) opened { «end» := lead }
          let v5 ←
            alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone
              s1
          ok (e1, v5, self.correlations)
        else
          do
          let v5 ←
            if step = 2#usize
            then
              do
              let s1 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice
                  moulin_core.field.Fp) opened { «end» := lead }
              alloc.slice.Slice.to_vec
                moulin_core.field.Fp.Insts.CoreCloneClone s1
            else ok self.correlations
          ok (e1, self.nonces, v5)
      ok (e3, self.images, v3, v4)
  let b ← engine.Engine.deals_in e2
  let self1 ←
    if b
    then
      do
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          moulin_core.field.Fp) v3 { start := lead }
      let c ← coins.Coins.land self.coins step s1
      let self2 ←
        if step = 0#usize
        then
          do
          let v4 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              moulin_core.field.Fp) v4 { «end» := lead }
          plain.Plain.impl.nonces
            {
              self
                with
                engine := e2,
                coins := c,
                images := v,
                nonces := v1,
                correlations := v2
            } e s2
        else
          if step = 1#usize
          then
            do
            let v4 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
            let s2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                moulin_core.field.Fp) v4 { «end» := lead }
            plain.Plain.correlate
              {
                self
                  with
                  engine := e2,
                  coins := c,
                  images := v,
                  nonces := v1,
                  correlations := v2
              } e s2
          else
            ok
              {
                self
                  with
                  engine := e2,
                  coins := c,
                  images := v,
                  nonces := v1,
                  correlations := v2
              }
      if step < 5#usize
      then
        let i3 ← step + 1#usize
        let w ← coins.Coins.open self2.coins i3 self2.engine.work
        ok { self2 with engine := { self2.engine with work := w } }
      else plain.Plain.tie self2 e.task.attempts
    else
      ok
        { self with engine := e2, images := v, nonces := v1, correlations := v2
        }
  let i3 ← Array.index_usize coins.STEPS 1#usize
  let i4 ← moulin_core.dist.COORDINATES + i3
  let i5 ← Array.index_usize coins.STEPS 2#usize
  let i6 ← moulin_core.ntt.N + i5
  let i7 ← Array.index_usize coins.STEPS 3#usize
  let i8 ← Array.index_usize coins.STEPS 4#usize
  let i9 ← Array.index_usize coins.STEPS 5#usize
  let i10 ← coins.TIED
  let i11 ← 2#usize * i10
  let i12 ← 2#usize + i11
  let count ←
    Array.index_usize (Array.make 6#usize [ i4, i6, i7, i8, i9, i12 ]) step
  let i13 ← count * e.task.attempts
  let (p, e3) ← engine.Engine.open self1.engine e.ch i13
  ok (p, { self1 with engine := e3 })

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::fourth]: loop body 2:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.fourth_loop0_loop0_loop0.body
  (counted : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (count : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) counted
    let i1 ← moulin_core.dist.BLOCK
    let i2 ← i1 * i
    let i3 ← i2 + g
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i3
    let count1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add count f
    ok (cont (iter1, count1))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::fourth]: loop 2:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.fourth_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (counted : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (g : Std.Usize) (count : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, count1) => plain.Plain.fourth_loop0_loop0_loop0.body counted g
      iter1 count1)
    (iter, count)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::fourth]: loop body 1:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.fourth_loop0_loop0.body
  (left : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (counted : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (e : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some g =>
    let count ←
      plain.Plain.fourth_loop0_loop0_loop0
        { start := 0#usize, «end» := moulin_core.dist.BITS } counted g
        moulin_core.field.Fp.ZERO
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) left
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v g
    let w ← coins.Work.times e.work f count
    ok (cont (iter1, { e with work := w }))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::fourth]: loop 1:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.fourth_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (e : engine.Engine)
  (left : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (counted : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result engine.Engine
  := do
  loop
    (fun (iter1, e1) => plain.Plain.fourth_loop0_loop0.body left counted iter1
      e1)
    (iter, e)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::fourth]: loop body 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.plain.Plain.fourth_loop0.body
  (val : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (e : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some b =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
    let i ← plain.RUNS
    let i1 ← moulin_core.dist.BLOCK
    let i2 ← i * i1
    let i3 ← i2 * b
    let i4 ← plain.RUNS
    let i5 ← moulin_core.dist.BLOCK
    let i6 ← i4 * i5
    let i7 ← b + 1#usize
    let i8 ← i6 * i7
    let signs ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i3, «end» := i8 }
    let left ← plain.half_sum signs moulin_core.dist.V
    let i9 ← moulin_core.dist.BLOCK
    let i10 ← i9 * moulin_core.dist.SIGNS
    let i11 ← moulin_core.dist.SIGNS + moulin_core.dist.BITS
    let i12 ← moulin_core.dist.BLOCK
    let i13 ← i12 * i11
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) signs { start := i10, «end» := i13 }
    let counted ← engine.bits s
    let i14 ← moulin_core.dist.BLOCK
    let e1 ←
      plain.Plain.fourth_loop0_loop0 { start := 0#usize, «end» := i14 } e left
        counted
    ok (cont (iter1, e1))

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::fourth]: loop 0:
    Source: 'moulin/majority/src/plain.rs' -/
@[rust_loop]
def _root_.moulin_majority.plain.Plain.fourth_loop0
  (iter : core.ops.range.Range Std.Usize) (e : engine.Engine)
  (val : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result engine.Engine
  := do
  loop
    (fun (iter1, e1) => plain.Plain.fourth_loop0.body val iter1 e1)
    (iter, e)

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::fourth]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.fourth
  (self : plain.Plain) (e : prepare.Early) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) × plain.Plain)
  := do
  let (r, e1) ← engine.Engine.signs self.engine landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← engine.Engine.deals_in e1
    let i ←
      if b
      then do
           let i1 ← moulin_core.dist.ATTEMPTS
           e.task.attempts / i1
      else ok 0#usize
    let e2 ← plain.Plain.fourth_loop0 { start := 0#usize, «end» := i } e1 val
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
    let i1 := alloc.vec.Vec.len v1
    let i2 ← plain.RUNS
    let i3 ← i2 * moulin_core.dist.COORDINATES
    let i4 ← i3 * e.task.attempts
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i4
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v { start := i5 }
    let s1 ← engine.bits s
    let c ← coins.Coins.new s1
    let w ← coins.Coins.open c 0#usize e2.work
    let i6 ← Array.index_usize coins.STEPS 0#usize
    let i7 ← moulin_core.dist.COORDINATES + i6
    let i8 ← i7 * e.task.attempts
    let (message, e3) ← engine.Engine.open { e2 with work := w } e.ch i8
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) e.seeds
    let s2 := alloc.vec.Vec.deref v2
    let (s3, s4) := e3.kept
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
    let s5 := alloc.vec.Vec.deref v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s4
    let s6 := alloc.vec.Vec.deref v4
    let (v5, v6) ← rounding.Audit.answer e.audit e.ch e.params s2 s5 s6 message
    let s7 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
    let i9 ← moulin_core.fips.LEN_K
    let i10 ← i9 * e.task.attempts
    let v7 ← moulin_core.pack.Vector.values_q i10
    let s8 ← lift (Array.to_slice (Array.make 1#usize [ v7 ]))
    let f ← wire.Field.plain e.ch.group wire.Route.Word s7 s8
    let v8 ← alloc.vec.Vec.push v5 f
    let s9 ← channel.empty
    let v9 ← alloc.vec.Vec.push v6 s9
    ok (core.result.Result.Ok (v8, v9),
      { self with engine := e3, signs := val, coins := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, { self with engine := e1 })

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::third]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.third
  (self : plain.Plain) (e : prepare.Early) (landed : wire.Landed) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × plain.Plain)
  := do
  let ((fields, entries), e1) ← engine.Engine.squares self.engine e.ch landed
  let count ← 2#usize * e.task.attempts
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) e.seeds
  let s := alloc.vec.Vec.deref v
  let (s1, s2) := e1.kept
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
  let s3 := alloc.vec.Vec.deref v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
  let s4 := alloc.vec.Vec.deref v2
  let (field, entry) ←
    rounding.Dithers.round e.dithers e.ch e.params s s3 s4 count
  let fields1 ← alloc.vec.Vec.push fields field
  let entries1 ← alloc.vec.Vec.push entries entry
  let s5 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
  let v3 ← moulin_core.pack.Vector.bytes 64#usize
  let s6 ← lift (Array.to_slice (Array.make 1#usize [ v3 ]))
  let f ← wire.Field.plain e.ch.group wire.Route.Word s5 s6
  let fields2 ← alloc.vec.Vec.push fields1 f
  let s7 ← channel.empty
  let entries2 ← alloc.vec.Vec.push entries1 s7
  ok ((fields2, entries2), { self with engine := e1 })

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::step]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.step
  (self : plain.Plain) (e : prepare.Early) (landed : wire.Landed) :
  Result ((core.result.Result (Option ((alloc.vec.Vec wire.Field) ×
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))) Abort)
    × plain.Plain)
  := do
  match e.ch.round.val with
  | 2 =>
    let (p, e1) ← engine.Engine.deal self.engine e.ch
    ok (core.result.Result.Ok (some p), { self with engine := e1 })
  | 3 =>
    let (p, self1) ← plain.Plain.third self e landed
    ok (core.result.Result.Ok (some p), self1)
  | 4 =>
    let (r, self1) ← plain.Plain.fourth self e landed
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
  | 11 =>
    let (r, self1) ← plain.Plain.keep self e landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let p ← engine.Engine.check_start self1.engine e.ch
      ok (core.result.Result.Ok (some p), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | _ =>
    if 5#usize <= e.ch.round
    then
      if e.ch.round <= 10#usize
      then
        let (p, self1) ← plain.Plain.program self e landed
        ok (core.result.Result.Ok (some p), self1)
      else
        let i ← e.ch.round - 11#usize
        let (r, e1) ← engine.Engine.check self.engine e.ch landed i
        ok (r, { self with engine := e1 })
    else
      let i ← e.ch.round - 11#usize
      let (r, e1) ← engine.Engine.check self.engine e.ch landed i
      ok (r, { self with engine := e1 })

/-- [moulin_majority::plain::{moulin_majority::plain::Plain}::new]:
    Source: 'moulin/majority/src/plain.rs' -/
def _root_.moulin_majority.plain.Plain.new (task : committee.Task) : Result plain.Plain := do
  let i ← 6130#usize * task.attempts
  let i1 ← i + moulin_core.dist.COORDINATES
  let i2 ← Array.index_usize task.extra 0#usize
  let i3 ← i1 + i2
  let i4 ← 2#usize * moulin_core.dist.COORDINATES
  let i5 ← i4 * task.attempts
  let i6 ← Array.index_usize task.extra 1#usize
  let i7 ← i5 + i6
  let i8 ← 62716#usize * task.attempts
  let i9 ← 3981#usize * task.attempts
  let i10 ← 2#usize * task.attempts
  let i11 ← i10 + 1#usize
  let i12 ← i11 * moulin_core.dist.COORDINATES
  let i13 ← 72329#usize * task.attempts
  let signs ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let coins1 ← coins.Coins.Insts.CoreDefaultDefault.default
  let outputs ← prepare.Outputs.Insts.CoreDefaultDefault.default
  let e ←
    engine.Engine.new
      {
        signs := i8,
        masks := i9,
        kept := (Array.make 2#usize [ i3, i7 ]),
        first := i12,
        products := i13
      }
  ok
    {
      engine := e,
      signs,
      coins := coins1,
      images := (alloc.vec.Vec.new moulin_core.field.Fq),
      nonces := (alloc.vec.Vec.new moulin_core.field.Fp),
      correlations := (alloc.vec.Vec.new moulin_core.field.Fp),
      outputs
    }

/-- [moulin_majority::plain::_]
    Source: 'moulin/majority/src/plain.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.plain._ : Result Unit := do
  let i ← plain.RUNS
  let i1 ← i * moulin_core.dist.COORDINATES
  let i2 ← i1 + coins.COIN_BITS
  massert (i2 = 62716#usize)

end moulin_majority
