-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Claims
import Rust.GraupelKeygen.Funs.Draws
import Rust.GraupelKeygen.Funs.Error
import Rust.GraupelKeygen.Funs.GraupelCoreSrcTable
import Rust.GraupelKeygen.Funs.Hash
import Rust.GraupelKeygen.Funs.Layout
import Rust.GraupelKeygen.Funs.Projection
import Rust.GraupelKeygen.Funs.Rounds
import Rust.GraupelKeygen.Funs.Upload
import Rust.GraupelKeygen.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Hash
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::late::FORMS]
    Source: 'graupel/keygen/src/late.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.late.FORMS : Result Std.Usize := do
  let i ← 2#usize * draws.places.PROJECTION
  let i1 ← 2#usize + i
  i1 + draws.places.DIGITS

/-- [graupel_keygen::late::LIMBS_AT_ONCE]
    Source: 'graupel/keygen/src/late.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.late.LIMBS_AT_ONCE : Std.Usize := 64#usize

/-- [graupel_keygen::late::{graupel_keygen::late::Stored}::table]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Stored.impl.table (self : late.Stored) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.table)

/-- [graupel_keygen::late::{graupel_keygen::late::Stored}::table_hash]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Stored.table_hash
  (self : late.Stored) : Result (Array Std.U8 64#usize) := do
  let group ← graupel.key.KeyShare.impl.group self.share
  ok group.table

/-- [graupel_keygen::late::{graupel_keygen::late::Stored}::admit]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Stored.admit
  (self : late.Stored) (standing : Slice (Array Std.U8 129#usize)) :
  Result (core.result.Result late.Admitted error.Abort)
  := do
  let a ← graupel.key.KeyShare.impl.committee self.share
  let i ← graupel.key.KeyShare.impl.party self.share
  let taken ← graupel_reshare.place_taken standing a i
  let r ← error.check error.Abort.Committee (¬ taken)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok
      {
        table := self.table,
        share := self.share,
        tags := self.tags,
        t0 := self.t0
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      late.Admitted (core.convert.FromSame error.Abort) residual

/-- [graupel_keygen::late::{impl graupel_keygen::draws::Streams for graupel_keygen::late::ErrorKey}::stream]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.ErrorKey.Insts.Graupel_keygenDrawsStreams.stream
  (self : late.ErrorKey) (step : Slice Std.U8) (number : Std.U16) :
  Result (core.result.Result moulin_core.hash.Stream moulin_mpc.error.Abort)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self
  let s := alloc.vec.Vec.deref v
  let a ← lift (core.num.U16.to_le_bytes number)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ step, s1 ]))
  let s3 ← moulin_core.hash.prf s moulin_mpc.labels.DRAW s2
  ok (core.result.Result.Ok s3)

/-- Trait implementation: [graupel_keygen::late::{impl graupel_keygen::draws::Streams for graupel_keygen::late::ErrorKey}]
    Source: 'graupel/keygen/src/late.rs' -/
@[reducible]
def _root_.graupel_keygen.late.ErrorKey.Insts.Graupel_keygenDrawsStreams : draws.Streams
  late.ErrorKey := {
  stream := late.ErrorKey.Insts.Graupel_keygenDrawsStreams.stream
}

/-- [graupel_keygen::late::add_narrowed]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.add_narrowed_loop.body
  (values : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (IScalar.cast .I64 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [graupel_keygen::late::add_narrowed]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.add_narrowed_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (values : Slice Std.I128) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => late.add_narrowed_loop.body values iter1 out1)
    (iter, out)

/-- [graupel_keygen::late::add_narrowed]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.add_narrowed
  (out : alloc.vec.Vec Std.I64) (values : Slice Std.I128) :
  Result (alloc.vec.Vec Std.I64)
  := do
  let i := Slice.len values
  late.add_narrowed_loop { start := 0#usize, «end» := i } out values

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::new]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Own.new (masks : draws.Masks) : Result late.Own := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) masks.secrets
  let r ← draws.places.A
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I128) v
      r
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) masks.gamma_noise
  let s1 := alloc.vec.Vec.deref v1
  let v2 ← upload.gamma_share s s1
  let gamma ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v2
  let i ← draws.places.BARE
  let v3 := alloc.vec.Vec.with_capacity Std.I64 i
  let bare ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v3
  let (v4, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) bare
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) masks.projections
  let s2 := alloc.vec.Vec.deref v5
  let v6 ← late.add_narrowed v4 s2
  let bare1 := deref_mut_back v6
  let (v7, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) bare1
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) masks.m2
  let s3 := alloc.vec.Vec.deref v8
  let v9 ← late.add_narrowed v7 s3
  let bare2 := deref_mut_back1 v9
  let (v10, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) bare2
  let v11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) masks.m3
  let s4 := alloc.vec.Vec.deref v11
  let v12 ← late.add_narrowed v10 s4
  let bare3 := deref_mut_back2 v12
  let (v13, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) bare3
  let v14 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) masks.digits
  let s5 := alloc.vec.Vec.deref v14
  let v15 ← late.add_narrowed v13 s5
  let bare4 := deref_mut_back3 v15
  let (v16, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) bare4
  let r1 ← draws.places.BARE_N
  let (s6, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) v16 r1
  let v17 ← claims.claims
  let s7 := alloc.vec.Vec.deref v17
  let s8 ← upload.adjust_digits s6 s7
  let v18 := index_mut_back s8
  let bare5 := deref_mut_back4 v18
  let (v19, deref_mut_back5) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) bare5
  let v20 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) gamma
  let s9 := alloc.vec.Vec.deref v20
  let v21 ← alloc.vec.Vec.extend_from_slice core.clone.CloneI64 v19 s9
  let i1 ← draws.places.SECRETS
  let v22 := alloc.vec.Vec.with_capacity Std.I64 i1
  let secrets ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v22
  let (v23, deref_mut_back6) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) secrets
  let v24 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) masks.secrets
  let s10 := alloc.vec.Vec.deref v24
  let v25 ← late.add_narrowed v23 s10
  let secrets1 := deref_mut_back6 v25
  let bare6 := deref_mut_back5 v21
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.I16)
  ok { secrets := secrets1, bare := bare6, errors := z }

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::dealt]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Own.dealt_loop0_loop0.body
  (each : Std.Usize) (digits : Slice Std.I64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← each * c
    let i2 ← c + 1#usize
    let i3 ← each * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) digits { start := i1, «end» := i3 }
    let i4 ← Array.index_usize graupel_fhe.opening.PRIMES i
    let i5 ← upload.joined s i4
    let v1 ← alloc.vec.Vec.push v i5
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::dealt]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Own.dealt_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (each : Std.Usize)
  (digits : Slice Std.I64) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (i : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => late.Own.dealt_loop0_loop0.body each digits i iter1
      out1)
    (iter, out)

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::dealt]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Own.dealt_loop0.body
  (mask : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (each : Std.Usize)
  (digits : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) mask
    let i1 ← i * draws.places.OPENING
    let i2 ← i + 1#usize
    let i3 ← i2 * draws.places.OPENING
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v1 { start := i1, «end» := i3 }
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s
    let i4 ← claims.ON_SHARES
    let out1 := deref_mut_back v2
    let out2 ←
      late.Own.dealt_loop0_loop0 { start := 0#usize, «end» := i4 } each digits
        out1 i
    ok (cont (iter1, out2))

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::dealt]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Own.dealt_loop0
  (iter : core.ops.range.Range Std.Usize)
  (mask : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (each : Std.Usize)
  (digits : Slice Std.I64) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => late.Own.dealt_loop0.body mask each digits iter1
      out1)
    (iter, out)

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::dealt]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Own.dealt
  (self : late.Own) (ring : graupel_fhe.opening.Ring) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) self.secrets
  let r ← draws.places.OK
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) v
      r
  let z ← graupel_fhe.opening.Ring.from_integers ring s
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v1
  let mask ← graupel_fhe.opening.Ring.residues ring s1 draws.places.OPENING
  let all ← claims.claims
  let i := alloc.vec.Vec.len all
  let i1 ← i - 1#usize
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
      all i1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) self.bare
  let r1 ← draws.places.BARE_N
  let i2 ← claims.ON_SHARES
  let i3 ← i2 * c.digits
  let i4 ← r1.end - i3
  let r2 ← draws.places.BARE_N
  let digits ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) v2
      { r2 with start := i4 }
  let i5 ← rounds.POINT
  let i6 ← graupel_fhe.opening.LIMBS * i5
  let v3 := alloc.vec.Vec.with_capacity Std.U32 i6
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
  late.Own.dealt_loop0 { start := 0#usize, «end» := graupel_fhe.opening.LIMBS }
    mask c.digits digits out

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::add_error]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Own.add_error_loop.body
  («at» : Std.Usize) (error1 : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize) (self : late.Own) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × late.Own) late.Own)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) error1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) self.errors
    let i2 ← «at» + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I16)
        v1 i2
    let i3 ← lift (IScalar.cast .I16 i1)
    let v2 := index_mut_back i3
    let z := deref_mut_back v2
    ok (cont (iter1, { self with errors := z }))

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::add_error]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Own.add_error_loop
  (iter : core.ops.range.Range Std.Usize) (self : late.Own) («at» : Std.Usize)
  (error1 : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result late.Own
  := do
  loop
    (fun (iter1, self1) => late.Own.add_error_loop.body «at» error1 iter1
      self1)
    (iter, self)

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::add_error]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Own.add_error
  (self : late.Own) (so_far : core.result.Result Unit moulin_mpc.error.Abort)
  (errors : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  (key : late.ErrorKey) (r : Std.Usize) (row : graupel_fhe.table.Row)
  («at» : Std.Usize) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × late.Own ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I64))))
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch so_far
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b : Bool ←
      match row.kind with
      | graupel_fhe.table.RowKind.SigningKey => ok false
      | graupel_fhe.table.RowKind.Zero => ok false
      | graupel_fhe.table.RowKind.Lock => ok false
      | graupel_fhe.table.RowKind.Relinearize => ok false
      | graupel_fhe.table.RowKind.ToOpening => ok false
      | graupel_fhe.table.RowKind.Rotate16 => ok false
      | graupel_fhe.table.RowKind.Frobenius => ok false
      | graupel_fhe.table.RowKind.InvertZeta5 => ok false
      | graupel_fhe.table.RowKind.RotateSource => ok false
      | graupel_fhe.table.RowKind.Zeta11Source => ok false
      | graupel_fhe.table.RowKind.InvertSource => ok false
      | graupel_fhe.table.RowKind.Seed => ok true
      | graupel_fhe.table.RowKind.ConjugateKey => ok false
      | graupel_fhe.table.RowKind.Gamma => ok false
    let r1 ←
      draws.row_errors late.ErrorKey.Insts.Graupel_keygenDrawsStreams key r
        row.count b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let self1 ←
        late.Own.add_error_loop { start := 0#usize, «end» := row.count } self
          «at» val
      let errors1 ← alloc.vec.Vec.push errors val
      ok (core.result.Result.Ok (), self1, errors1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r2, self, errors)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self, errors)

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::projected]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Own.projected_loop.body
  (raised : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (field : moulin_mpc.wire.Field) (iter : core.ops.range.Range Std.Usize)
  (message : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some b =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) field.entry b
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) raised
    let i ← b * draws.places.PROJECTION
    let i1 ← b + 1#usize
    let i2 ← i1 * draws.places.PROJECTION
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        v1 { start := i, «end» := i2 }
    let message1 ← moulin_core.pack.Vector.write_words v message s
    ok (cont (iter1, message1))

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::projected]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Own.projected_loop
  (iter : core.ops.range.Range Std.Usize)
  (raised : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (field : moulin_mpc.wire.Field) (message : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message1) => late.Own.projected_loop.body raised field iter1
      message1)
    (iter, message)

/-- [graupel_keygen::late::{graupel_keygen::late::Own}::projected]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Own.projected
  (self : late.Own) (matrix : projection.Projection) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) error.Abort)
  := do
  let i ← projection.ALL_GROUPS
  let i1 ← i * draws.places.PROJECTION
  let v := alloc.vec.Vec.with_capacity Std.I128 i1
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) sums
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I16.Insts.ZeroizeDefaultIsZeroes)) self.errors
  let s := alloc.vec.Vec.deref v2
  let v3 ← projection.Projection.of_errors matrix s
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v4
  let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneI128 v1 s1
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) self.bare
  let r ← draws.places.BARE_GAMMA
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) v6
      r
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) self.secrets
  let r1 ← draws.places.A
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) v7
      r1
  let v8 ← projection.tie s2 s3
  let tie ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v8
  let sums1 := deref_mut_back v5
  let (v9, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) sums1
  let v10 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) tie
  let s4 := alloc.vec.Vec.deref v10
  let v11 ← projection.Projection.of_integers matrix s4
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v11
  let v12 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) z1
  let s5 := alloc.vec.Vec.deref v12
  let v13 ← alloc.vec.Vec.extend_from_slice core.clone.CloneI128 v9 s5
  let sums2 := deref_mut_back1 v13
  let v14 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) sums2
  let s6 := alloc.vec.Vec.deref v14
  let v15 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) self.bare
  let r2 ← draws.places.BARE_M
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
      v15 r2
  let o ← projection.masked s6 s7
  match o with
  | none => ok (core.result.Result.Err error.Abort.OwnWidth)
  | some raised =>
    let o1 ← rounds.of_uploaders rounds.PROJECT
    let r3 ← moulin_mpc.error.due o1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 ← projection.ALL_GROUPS
      let message ←
        late.Own.projected_loop { start := 0#usize, «end» := i2 } raised val
          (alloc.vec.Vec.new Std.U8)
      ok (core.result.Result.Ok message)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort residual

/-- [graupel_keygen::late::own_value]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.own_value
  (own : Option late.Own) (k : Std.Usize) : Result Std.I64 := do
  match own with
  | none => ok 0#i64
  | some own1 =>
    let i ← draws.places.SECRETS
    if k < i
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) own1.secrets
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v k
    else
      let i1 ← claims.BARE_AT
      if k >= i1
      then
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) own1.bare
        let i2 ← claims.BARE_AT
        let i3 ← k - i2
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v
          i3
      else ok 0#i64

/-- [graupel_keygen::late::shift_of]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.shift_of
  (shift : Slice moulin_core.field.Fp) (k : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i ← claims.BARE_AT
  if k < i
  then ok moulin_core.field.Fp.ZERO
  else let i1 ← claims.BARE_AT
       let i2 ← k - i1
       Slice.index_usize shift i2

/-- [graupel_keygen::late::added]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.added_loop.body
  (form : moulin_core.pack.Vector) (limb : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        values i
    let i2 ← Slice.index_usize limb i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i1 + i3
    let sum ← i4 % form.modulus
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        values i
    let values1 := index_mut_back sum
    ok (cont (iter1, values1))

/-- [graupel_keygen::late::added]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.added_loop
  (iter : core.ops.range.Range Std.Usize) (form : moulin_core.pack.Vector)
  (limb : Slice Std.U32) (values : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, values1) => late.added_loop.body form limb iter1 values1)
    (iter, values)

/-- [graupel_keygen::late::added]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.added
  (form : moulin_core.pack.Vector) (sums : Slice Std.U8) (limb : Slice Std.U32)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  let values ← moulin_core.pack.Vector.read_words form sums
  let i := alloc.vec.Vec.len values
  late.added_loop { start := 0#usize, «end» := i } form limb values

/-- [graupel_keygen::late::limb_bytes]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.limb_bytes
  (form : moulin_core.pack.Vector) (reply : Slice Std.U8)
  (rows : Slice (alloc.vec.Vec Std.U32)) (job : Array Std.Usize 3#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← Array.index_usize job 2#usize
  let i1 ← Array.index_usize job 2#usize
  let i2 ← moulin_core.pack.Vector.len form
  let i3 ← i1 + i2
  let sums ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) reply { start := i, «end» := i3 }
  let i4 ← Array.index_usize job 0#usize
  let v ← Slice.index_usize rows i4
  let i5 ← Array.index_usize job 1#usize
  let i6 ← Array.index_usize job 1#usize
  let i7 ← i6 + form.count
  let limb ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) v
      { start := i5, «end» := i7 }
  let i8 ← moulin_core.pack.Vector.len form
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i8
  let v1 ← late.added form sums limb
  let s := alloc.vec.Vec.deref v1
  graupel.wire.write bytes s form.modulus

/-- [graupel_keygen::late::jobs]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.jobs_loop0_loop0.body
  (forms : Slice moulin_core.pack.Vector)
  (rows : alloc.vec.Vec graupel_fhe.table.Row) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (jobs : alloc.vec.Vec (Array Std.Usize 3#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 3#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.Usize 3#usize))
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (jobs, «at»))
  | some i =>
    let i1 := alloc.vec.Vec.len jobs
    let v ← Slice.index_usize forms i1
    let bytes ← moulin_core.pack.Vector.len v
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) rows r
    let i2 ← i * r1.count
    let jobs1 ←
      alloc.vec.Vec.push jobs (Array.make 3#usize [ r, i2, «at» ] : Array
        Std.Usize 3#usize)
    let at1 ← «at» + bytes
    ok (cont (iter1, jobs1, at1))

/-- [graupel_keygen::late::jobs]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.jobs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (forms : Slice moulin_core.pack.Vector)
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (jobs : alloc.vec.Vec (Array Std.Usize 3#usize)) («at» : Std.Usize)
  (r : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 3#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, jobs1, at1) => late.jobs_loop0_loop0.body forms rows r iter1
      jobs1 at1)
    (iter, jobs, «at»)

/-- [graupel_keygen::late::jobs]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.jobs_loop0.body
  (forms : Slice moulin_core.pack.Vector)
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (iter : core.ops.range.Range Std.Usize)
  (jobs : alloc.vec.Vec (Array Std.Usize 3#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 3#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.Usize 3#usize))
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (jobs, «at»))
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) rows r
    let i := alloc.vec.Vec.len r1.primes
    let (jobs1, at1) ←
      late.jobs_loop0_loop0 { start := 0#usize, «end» := i } forms rows jobs
        «at» r
    ok (cont (iter1, jobs1, at1))

/-- [graupel_keygen::late::jobs]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.jobs_loop0
  (iter : core.ops.range.Range Std.Usize)
  (forms : Slice moulin_core.pack.Vector)
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (jobs : alloc.vec.Vec (Array Std.Usize 3#usize)) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 3#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, jobs1, at1) => late.jobs_loop0.body forms rows iter1 jobs1
      at1)
    (iter, jobs, «at»)

/-- [graupel_keygen::late::jobs]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.jobs
  (forms : Slice moulin_core.pack.Vector) :
  Result ((alloc.vec.Vec (Array Std.Usize 3#usize)) × Std.Usize)
  := do
  let rows ← ext.rows_in_order
  let i := alloc.vec.Vec.len rows
  late.jobs_loop0 { start := 0#usize, «end» := i } forms rows
    (alloc.vec.Vec.new (Array Std.Usize 3#usize)) 0#usize

/-- [graupel_keygen::late::add_limbs]: loop body 0:
    Source: 'graupel/keygen/src/parallel.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.add_limbs_loop0.body
  (forms : Slice moulin_core.pack.Vector) (reply : Slice Std.U8)
  (rows : Slice (alloc.vec.Vec Std.U32))
  (jobs : Slice (Array Std.Usize 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let v ← Slice.index_usize forms k
    let a ← Slice.index_usize jobs k
    let v1 ← late.limb_bytes v reply rows a
    let all1 ← alloc.vec.Vec.push all v1
    ok (cont (iter1, all1))

/-- [graupel_keygen::late::add_limbs]: loop 0:
    Source: 'graupel/keygen/src/parallel.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.add_limbs_loop0
  (iter : core.ops.range.Range Std.Usize)
  (forms : Slice moulin_core.pack.Vector) (reply : Slice Std.U8)
  (rows : Slice (alloc.vec.Vec Std.U32))
  (jobs : Slice (Array Std.Usize 3#usize))
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1) => late.add_limbs_loop0.body forms reply rows jobs iter1
      all1)
    (iter, all)

/-- [graupel_keygen::late::add_limbs]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.add_limbs_loop1.body
  (written : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (table : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some k =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) written k
    let s := alloc.vec.Vec.deref v
    let table1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 table s
    ok (cont (iter1, table1))

/-- [graupel_keygen::late::add_limbs]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.add_limbs_loop1
  (iter : core.ops.range.Range Std.Usize) (table : alloc.vec.Vec Std.U8)
  (written : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, table1) => late.add_limbs_loop1.body written iter1 table1)
    (iter, table)

/-- [graupel_keygen::late::add_limbs]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.add_limbs
  (table : alloc.vec.Vec Std.U8) (forms : Slice moulin_core.pack.Vector)
  (reply : Slice Std.U8) (rows : Slice (alloc.vec.Vec Std.U32))
  (jobs : Slice (Array Std.Usize 3#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len jobs
  let all := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len jobs
  let written ←
    late.add_limbs_loop0 { start := 0#usize, «end» := i1 } forms reply rows
      jobs all
  let i2 := alloc.vec.Vec.len written
  late.add_limbs_loop1 { start := 0#usize, «end» := i2 } table written

/-- [graupel_keygen::late::add_point]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.add_point
  (so_far : core.result.Result Unit moulin_mpc.error.Abort)
  (ring : graupel_fhe.opening.Ring) (sum : Slice Std.U32)
  (bytes : Slice Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (Slice Std.U32))
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch so_far
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← rounds.POINT
    let r ← graupel.sharing.read bytes i
    match r with
    | core.result.Result.Ok point =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) point
      let s := alloc.vec.Vec.deref v
      let sum1 ← graupel_fhe.opening.Ring.add ring sum s
      ok (core.result.Result.Ok (), sum1)
    | core.result.Result.Err _ =>
      ok (core.result.Result.Err moulin_mpc.error.Abort.Form, sum)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r, sum)

/-- [graupel_keygen::late::add_from]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.add_from_loop.body
  («at» : Std.Usize) (part : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let i ← «at» + k
    let f ← Slice.index_usize values i
    let f1 ← Slice.index_usize part k
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let i1 ← «at» + k
    let s ← Slice.update values i1 f2
    ok (cont (iter1, s))

/-- [graupel_keygen::late::add_from]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.add_from_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  («at» : Std.Usize) (part : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => late.add_from_loop.body «at» part iter1 values1)
    (iter, values)

/-- [graupel_keygen::late::add_from]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.add_from
  (values : Slice moulin_core.field.Fp) («at» : Std.Usize)
  (part : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len part
  late.add_from_loop { start := 0#usize, «end» := i } values «at» part

/-- [graupel_keygen::late::elements]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.elements_loop.body
  (values : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Slice.index_usize values i1
    let f ← moulin_core.field.Fp.reduce i2
    let i3 ← 3#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize values i4
    let f1 ← moulin_core.field.Fp.reduce i5
    let i6 ← 3#usize * i
    let i7 ← i6 + 2#usize
    let i8 ← Slice.index_usize values i7
    let f2 ← moulin_core.field.Fp.reduce i8
    let out1 ←
      alloc.vec.Vec.push out (Array.make 3#usize [ f, f1, f2 ] : Array
        moulin_core.field.Fp 3#usize)
    ok (cont (iter1, out1))

/-- [graupel_keygen::late::elements]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.elements_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U64)
  (out : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, out1) => late.elements_loop.body values iter1 out1)
    (iter, out)

/-- [graupel_keygen::late::elements]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.elements
  (values : Slice Std.U64) : Result (alloc.vec.Vec moulin_core.field.F3) := do
  let i := Slice.len values
  let i1 ← i / 3#usize
  let out := alloc.vec.Vec.with_capacity moulin_core.field.F3 i1
  let i2 := Slice.len values
  let i3 ← i2 / 3#usize
  late.elements_loop { start := 0#usize, «end» := i3 } values out

/-- [graupel_keygen::late::lists]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.lists_loop0_loop0.body
  (forms : alloc.vec.Vec moulin_core.pack.Vector) (entry : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (lists : alloc.vec.Vec Std.U64)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.Usize) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lists)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms i
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms i
    let i1 ← moulin_core.pack.Vector.len v1
    let i2 ← «at» + i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) entry { start := «at», «end» := i2 }
    let v2 ← moulin_core.pack.Vector.read_words v s
    let s1 := alloc.vec.Vec.deref v2
    let lists1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 lists s1
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms i
    let i3 ← moulin_core.pack.Vector.len v3
    let at1 ← «at» + i3
    ok (cont (iter1, lists1, at1))

/-- [graupel_keygen::late::lists]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.lists_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec moulin_core.pack.Vector)
  (lists : alloc.vec.Vec Std.U64) (entry : Slice Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, lists1, at1) => late.lists_loop0_loop0.body forms entry iter1
      lists1 at1)
    (iter, lists, «at»)

/-- [graupel_keygen::late::lists]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.lists_loop0.body
  (landed : moulin_mpc.channel.Landed)
  (forms : alloc.vec.Vec moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize) (lists : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lists)
  | some place =>
    let entry ← moulin_mpc.channel.Landed.entry landed 1#usize place
    let i := alloc.vec.Vec.len forms
    let lists1 ←
      late.lists_loop0_loop0 { start := 0#usize, «end» := i } forms lists entry
        0#usize
    ok (cont (iter1, lists1))

/-- [graupel_keygen::late::lists]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.lists_loop0
  (iter : core.ops.range.Range Std.Usize) (landed : moulin_mpc.channel.Landed)
  (forms : alloc.vec.Vec moulin_core.pack.Vector)
  (lists : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, lists1) => late.lists_loop0.body landed forms iter1 lists1)
    (iter, lists)

/-- [graupel_keygen::late::lists]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.lists
  (landed : moulin_mpc.channel.Landed) (parties : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let f ← moulin_mpc.channel.Landed.field landed 1#usize
  late.lists_loop0 { start := 0#usize, «end» := parties } landed f.entry
    (alloc.vec.Vec.new Std.U64)

/-- [graupel_keygen::late::padded]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.padded
  (channel : moulin_mpc.channel.Channel) (round : Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U16 round)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice channel.digest)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s4 ←
    moulin_mpc.channel.Channel.add_zero
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar channel hash.label.LATE
      s2 s3
  let v3 := deref_mut_back1 s4
  let shares1 := deref_mut_back v3
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares1
  let s5 := alloc.vec.Vec.deref v4
  moulin_core.pack.write_values
    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s5

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::send]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.send
  (self : late.Late) (round : moulin_mpc.channel.Round) :
  Result ((core.result.Result late.Step error.Abort) × late.Late)
  := do
  let (o, c) ← moulin_mpc.channel.Channel.send self.channel round
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok (late.Step.Send val), { self with channel := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        late.Step error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { self with channel := c })

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::send_values]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.send_values
  (self : late.Late)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (more : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result late.Step error.Abort) × late.Late)
  := do
  let v ← late.padded self.channel self.round shares
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (ret1, _) ← alloc.vec.Vec.append Global ret more
  let v1 ← rounds.of_all self.round
  let r ← moulin_mpc.channel.Round.with_first v1 ret1
  late.Late.send self r

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::kept]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.kept
  (self : late.Late) :
  Result (core.result.Result (moulin_mpc.mac.Rows × moulin_mpc.mac.Rows)
    error.Abort)
  := do
  let o ← core.option.Option.as_ref self.rows
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (moulin_mpc.mac.Rows × moulin_mpc.mac.Rows)
      error.Abort.Insts.CoreConvertFromAbort residual

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::coin_share]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.coin_share_loop.body
  (small : moulin_mpc.mac.Rows) (iter : core.ops.range.Range Std.Usize)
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
    let i1 ← i / 3#usize
    let i2 ← i % 3#usize
    let f ← moulin_mpc.mac.Rows.mask small i1 i2
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f
    ok (cont (iter1, out1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::coin_share]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.coin_share_loop
  (iter : core.ops.range.Range Std.Usize) (small : moulin_mpc.mac.Rows)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => late.Late.coin_share_loop.body small iter1 out1)
    (iter, out)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::coin_share]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.coin_share
  (self : late.Late) (k : Std.Usize) :
  Result (core.result.Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) error.Abort)
  := do
  let r ← late.Late.kept self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, small) := val
    let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp claims.COIN
    let out ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let i ← claims.COIN * k
    let i1 ← k + 1#usize
    let i2 ← claims.COIN * i1
    let out1 ← late.Late.coin_share_loop { start := i, «end» := i2 } small out
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
      (core.convert.FromSame error.Abort) residual

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::begin]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.begin_loop.body
  (own : Option late.Own) (long : moulin_mpc.mac.Rows)
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some k =>
    let f ← moulin_mpc.mac.Rows.value long 0#usize k
    let i ← late.own_value own k
    let f1 ← projection.signed i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let shares1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares f2
    ok (cont (iter1, shares1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::begin]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.begin_loop
  (iter : core.ops.range.Range Std.Usize) (own : Option late.Own)
  (long : moulin_mpc.mac.Rows)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => late.Late.begin_loop.body own long iter1 shares1)
    (iter, shares)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::begin]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.begin
  (checked : early.Checked) (committee : graupel_reshare.Committee)
  (lasting : zeroize.Zeroizing (Array Std.U8 64#usize))
  (trial : Option Std.U64) :
  Result (core.result.Result (late.Late × late.Step) error.Abort)
  := do
  let a := Array.repeat 32#usize 0#u8
  let own ←
    match checked.masks with
    | none => ok none
    | some masks => do
                    let o ← late.Own.new masks
                    ok (some o)
  let a1 := Array.repeat 64#usize 0#u8
  let i ← rounds.POINT
  let i1 ← graupel_fhe.opening.LIMBS * i
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let mc ← moulin_mpc.check.MacCheck.idle
  let r ←
    late.Late.kept
      {
        channel := checked.channel,
        coins := checked.coins,
        committee,
        lasting,
        trial,
        round := rounds.MASK,
        rows := (some checked.rows),
        own,
        opened := (alloc.vec.Vec.new Std.I64),
        shift := (alloc.vec.Vec.new moulin_core.field.Fp),
        forms := (alloc.vec.Vec.new moulin_core.field.Fp),
        «public» :=
          {
            sid := checked.channel.sid,
            omega := (alloc.vec.Vec.new moulin_core.field.Fp),
            rho := a,
            table := (alloc.vec.Vec.new Std.U8),
            t := (alloc.vec.Vec.new Std.U32),
            projected := (alloc.vec.Vec.new Std.I128)
          },
        table_hash := a1,
        points := z,
        projection := none,
        totals := (alloc.vec.Vec.new Std.U64),
        check := mc
      }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (long, _) := val
    let i2 ← layout.LONG_MASKS + claims.COIN
    let v1 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i2
    let shares ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    let shares1 ←
      late.Late.begin_loop { start := 0#usize, «end» := layout.LONG_MASKS } own
        long shares
    let r1 ←
      late.Late.coin_share
        {
          channel := checked.channel,
          coins := checked.coins,
          committee,
          lasting,
          trial,
          round := rounds.MASK,
          rows := (some checked.rows),
          own,
          opened := (alloc.vec.Vec.new Std.I64),
          shift := (alloc.vec.Vec.new moulin_core.field.Fp),
          forms := (alloc.vec.Vec.new moulin_core.field.Fp),
          «public» :=
            {
              sid := checked.channel.sid,
              omega := (alloc.vec.Vec.new moulin_core.field.Fp),
              rho := a,
              table := (alloc.vec.Vec.new Std.U8),
              t := (alloc.vec.Vec.new Std.U32),
              projected := (alloc.vec.Vec.new Std.I128)
            },
          table_hash := a1,
          points := z,
          projection := none,
          totals := (alloc.vec.Vec.new Std.U64),
          check := mc
        } 0#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val1
      let s := alloc.vec.Vec.deref v2
      let shares2 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares1 s
      let (r2, late1) ←
        late.Late.send_values
          {
            channel := checked.channel,
            coins := checked.coins,
            committee,
            lasting,
            trial,
            round := rounds.MASK,
            rows := (some checked.rows),
            own,
            opened := (alloc.vec.Vec.new Std.I64),
            shift := (alloc.vec.Vec.new moulin_core.field.Fp),
            forms := (alloc.vec.Vec.new moulin_core.field.Fp),
            «public» :=
              {
                sid := checked.channel.sid,
                omega := (alloc.vec.Vec.new moulin_core.field.Fp),
                rho := a,
                table := (alloc.vec.Vec.new Std.U8),
                t := (alloc.vec.Vec.new Std.U32),
                projected := (alloc.vec.Vec.new Std.I128)
              },
            table_hash := a1,
            points := z,
            projection := none,
            totals := (alloc.vec.Vec.new Std.U64),
            check := mc
          } shares2 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok (late1, val2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (late.Late × late.Step) (core.convert.FromSame error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (late.Late × late.Step) (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (late.Late × late.Step) (core.convert.FromSame error.Abort) residual

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::sizes]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.sizes (self : late.Late) : Result (Std.Usize × Std.Usize) := do
  let i ← lift (UScalar.cast .Usize self.committee.threshold)
  let i1 := alloc.vec.Vec.len self.committee.keys
  ok (i, i1)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::matrix]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.matrix
  (self : late.Late) :
  Result (core.result.Result projection.Projection error.Abort)
  := do
  let o ← core.option.Option.as_ref self.projection
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      projection.Projection error.Abort.Insts.CoreConvertFromAbort residual

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::constant]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.constant
  (self : late.Late) (x : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  if self.channel.place = 0#usize
  then ok x
  else ok moulin_core.field.Fp.ZERO

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::values]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.values_loop.body
  (self : late.Late) (long : moulin_mpc.mac.Rows)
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
    let f ← moulin_mpc.mac.Rows.value long 0#usize k
    let s := alloc.vec.Vec.deref self.shift
    let f1 ← late.shift_of s k
    let f2 ← late.Late.constant self f1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f2
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f3
    ok (cont (iter1, out1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::values]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.values_loop
  (iter : core.ops.range.Range Std.Usize) (self : late.Late)
  (long : moulin_mpc.mac.Rows)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => late.Late.values_loop.body self long iter1 out1)
    (iter, out)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::values]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.values
  (self : late.Late) :
  Result (core.result.Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) error.Abort)
  := do
  let r ← late.Late.kept self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (long, _) := val
    let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp layout.LONG_MASKS
    let out ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let out1 ←
      late.Late.values_loop { start := 0#usize, «end» := layout.LONG_MASKS }
        self long out
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
      (core.convert.FromSame error.Abort) residual

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::receive_uploads]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.receive_uploads_loop.body
  (n : Std.Usize) (fields : alloc.vec.Vec moulin_mpc.wire.Field)
  (iter : core.ops.range.Range Std.Usize)
  (common : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done common)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.wire.Field) fields i
    let p ← rounds.first n
    let v ← moulin_mpc.wire.Field.common_in f p
    let s := alloc.vec.Vec.deref v
    let common1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone common s
    ok (cont (iter1, common1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::receive_uploads]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.receive_uploads_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (common : alloc.vec.Vec moulin_core.pack.Vector)
  (fields : alloc.vec.Vec moulin_mpc.wire.Field) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, common1) => late.Late.receive_uploads_loop.body n fields iter1
      common1)
    (iter, common)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::receive_uploads]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.receive_uploads
  (self : late.Late) (reply : Slice Std.U8) («private» : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec moulin_core.pack.Vector)
    error.Abort) × late.Late)
  := do
  let (t, n) ← late.Late.sizes self
  let o ← rounds.of_uploaders self.round
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ← rounds.first t
    let sums ← moulin_mpc.wire.Field.common_in val p
    let common ←
      alloc.vec.CloneVec.clone moulin_core.pack.Vector.Insts.CoreCloneClone
        sums
    let fields ← rounds.of_all self.round
    let i := alloc.vec.Vec.len fields
    let common1 ←
      late.Late.receive_uploads_loop { start := 0#usize, «end» := i } n common
        fields
    let s := alloc.vec.Vec.deref common1
    let cut ← moulin_core.pack.len s
    let a ←
      core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort
        moulin_mpc.error.Abort.Form
    let i1 := Slice.len reply
    let i2 ← cut + «private»
    let b : Bool ←
      if i1 = i2
      then
        do
        let s1 := alloc.vec.Vec.deref common1
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
            { «end» := cut }
        moulin_core.pack.fits s1 s2
      else ok false
    let r1 ← error.check a b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 ← lift (Array.to_slice self.channel.digest)
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := cut }
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
      let a1 ← moulin_core.hash.hash moulin_mpc.labels.VIEW s3
      ok (core.result.Result.Ok sums,
        { self with channel := { self.channel with digest := a1 } })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec moulin_core.pack.Vector) (core.convert.FromSame
          error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec moulin_core.pack.Vector)
        error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::other]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.other
  (self : late.Late) («from» : Std.Usize) («to» : Std.Usize) :
  Result Std.Usize
  := do
  if «from» = self.channel.place
  then ok «to»
  else ok «from»

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::tag]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.tag
  (self : late.Late) («from» : Std.Usize) («to» : Std.Usize)
  (key : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let other ← late.Late.other self «from» «to»
  let i ← moulin_mpc.parties.Parties.number_bytes self.channel.parties «from»
  let j ← moulin_mpc.parties.Parties.number_bytes self.channel.parties «to»
  let s ← moulin_mpc.channel.Channel.key self.channel other
  let v ← moulin_mpc.labels.Echo.name moulin_mpc.labels.Echo.Stored
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref i
  let s3 := alloc.vec.Vec.deref j
  let s4 ← lift (Array.to_slice self.channel.digest)
  let s5 ← lift (Array.to_slice key)
  let s6 ← lift (Array.to_slice (Array.make 5#usize [ s1, s2, s3, s4, s5 ]))
  let s7 ← moulin_core.hash.prf s moulin_mpc.labels.ECHO s6
  let (a, _) ← moulin_core.hash.Stream.bytes 32#usize s7
  ok a

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::add_tag]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.add_tag
  (self : late.Late) («from» : Std.Usize) («to» : Std.Usize)
  (key : Array Std.U8 64#usize) (tags : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if «from» != «to»
  then
    let a ← late.Late.tag self «from» «to» key
    let s ← lift (Array.to_slice a)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s
  else ok tags

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::tags]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.tags_loop0.body
  (self : late.Late) (me : Std.Usize) (id : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (tags : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some other =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) tags
    let v1 ← late.Late.add_tag self me other id v
    let tags1 := deref_mut_back v1
    ok (cont (iter1, tags1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::tags]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.tags_loop0
  (iter : core.ops.range.Range Std.Usize) (self : late.Late) (me : Std.Usize)
  (id : Array Std.U8 64#usize)
  (tags : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, tags1) => late.Late.tags_loop0.body self me id iter1 tags1)
    (iter, tags)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::tags]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.tags_loop1.body
  (self : late.Late) (me : Std.Usize) (id : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (tags : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some other =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) tags
    let v1 ← late.Late.add_tag self other me id v
    let tags1 := deref_mut_back v1
    ok (cont (iter1, tags1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::tags]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.tags_loop1
  (iter : core.ops.range.Range Std.Usize) (self : late.Late) (me : Std.Usize)
  (id : Array Std.U8 64#usize)
  (tags : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, tags1) => late.Late.tags_loop1.body self me id iter1 tags1)
    (iter, tags)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::tags]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.tags
  (self : late.Late) (me : Std.Usize) (n : Std.Usize)
  (handle : Array Std.U8 64#usize) (id : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← 2#usize * moulin_mpc.wire.TAG
  let i1 ← i * n
  let i2 ← 66#usize + i1
  let v := alloc.vec.Vec.with_capacity Std.U8 i2
  let tags ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) tags
  let s ← lift (Array.to_slice handle)
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let tags1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) tags1
  let i3 ← lift (UScalar.cast .U8 me)
  let i4 ← i3 + 1#u8
  let v4 ← alloc.vec.Vec.push v3 i4
  let tags2 := deref_mut_back1 v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) tags2
  let i5 ← lift (UScalar.cast .U8 n)
  let i6 ← i5 - 1#u8
  let v6 ← alloc.vec.Vec.push v5 i6
  let tags3 := deref_mut_back2 v6
  let tags4 ←
    late.Late.tags_loop0 { start := 0#usize, «end» := n } self me id tags3
  late.Late.tags_loop1 { start := 0#usize, «end» := n } self me id tags4

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::set_pair_key]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.set_pair_key
  (self : late.Late) (other : Std.Usize) (keys : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  if other != self.channel.place
  then
    let (low, high) ←
      if self.channel.place < other
      then
        do
        let i ← self.channel.place + 1#usize
        let i1 ← other + 1#usize
        ok (i, i1)
      else
        do
        let i ← other + 1#usize
        let i1 ← self.channel.place + 1#usize
        ok (i, i1)
    let s ← moulin_mpc.channel.Channel.key self.channel other
    let a ← graupel_reshare.hash.stored_pair_key s self.channel.sid low high
    let key ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let i ← moulin_mpc.channel.PAIR_KEY * other
    let i1 ← other + 1#usize
    let i2 ← moulin_mpc.channel.PAIR_KEY * i1
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) keys
        { start := i, «end» := i2 }
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    ok (index_mut_back s3)
  else ok keys

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::pair_keys]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.pair_keys_loop.body
  (self : late.Late) (iter : core.ops.range.Range Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some other =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) keys
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← late.Late.set_pair_key self other s
    let v1 := deref_mut_back1 s1
    let keys1 := deref_mut_back v1
    ok (cont (iter1, keys1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::pair_keys]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.pair_keys_loop
  (iter : core.ops.range.Range Std.Usize) (self : late.Late)
  (keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => late.Late.pair_keys_loop.body self iter1 keys1)
    (iter, keys)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::pair_keys]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.pair_keys
  (self : late.Late) (n : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← moulin_mpc.channel.PAIR_KEY * n
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let keys ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  late.Late.pair_keys_loop { start := 0#usize, «end» := n } self keys

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::store]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.store_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (points : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) points
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← rounds.POINT
    let i2 ← i * i1
    let i3 ← rounds.POINT
    let i4 ← i * i3
    let i5 ← i4 + draws.places.OPENING
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v1 { start := i2, «end» := i5 }
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s
    let points1 := deref_mut_back v2
    ok (cont (iter1, points1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::store]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.store_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (points : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, points1) => late.Late.store_loop.body z iter1 points1)
    (iter, points)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::store]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.store
  (self : late.Late) (landed : moulin_mpc.channel.Landed) :
  Result (core.result.Result late.Step error.Abort)
  := do
  let (r, mc) ← moulin_mpc.check.MacCheck.settle self.check self.channel landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let p ← late.Late.sizes { self with check := mc }
    let ring ← graupel_fhe.opening.Ring.new
    let (t, n) := p
    let i ← lift (UScalar.cast .U8 t)
    let i1 ← lift (UScalar.cast .U8 n)
    let s := alloc.vec.Vec.deref self.public.t
    let a ← upload.public_key self.public.rho s
    let r1 ← draws.places.OK
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
        self.opened r1
    let z ← graupel_fhe.opening.Ring.from_integers ring s1
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 := alloc.vec.Vec.deref v
    let share ← graupel_fhe.opening.Ring.residues ring s2 draws.places.OPENING
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) share
    let i2 := alloc.vec.Vec.len v1
    let v2 := alloc.vec.Vec.with_capacity Std.U32 i2
    let points ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
    let points1 ←
      late.Late.store_loop
        { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } self.points
        points
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) share
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) points1
    let s4 := alloc.vec.Vec.deref v4
    let s5 ← graupel_fhe.opening.Ring.add ring s3 s4
    let pair_keys ← late.Late.pair_keys { self with check := mc } n
    let id ←
      graupel.key.GroupKey.id
        {
          handle := self.channel.digest,
          threshold := i,
          parties := i1,
          public_key := a,
          table := self.table_hash
        }
    let tags ←
      late.Late.tags { self with check := mc } self.channel.place n
        self.channel.digest id
    let v5 := deref_mut_back1 s5
    let share1 := deref_mut_back v5
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) share1
    let s6 := alloc.vec.Vec.deref v6
    let z1 ← graupel.sharing.write s6
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z1
    let s7 := alloc.vec.Vec.deref v7
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) pair_keys
    let s8 := alloc.vec.Vec.deref v8
    let a1 ← graupel_reshare.hash.record s7 s8
    let record ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.lasting
    let s9 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) record
    let coin_key ←
      graupel_reshare.hash.reshare_coin_key s9 self.channel.digest a3
    let committee ← graupel_reshare.Committee.hash self.committee
    let i3 ← lift (UScalar.cast .U8 self.channel.place)
    let i4 ← i3 + 1#u8
    let a4 := Array.repeat 64#usize 0#u8
    let share2 ←
      graupel.key.KeyShare.new
        {
          handle := self.channel.digest,
          threshold := i,
          parties := i1,
          public_key := a,
          table := self.table_hash
        } i4 share1 pair_keys coin_key self.committee.order committee a4
    let v9 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) tags
    let s10 := alloc.vec.Vec.deref v9
    let r2 ← graupel_reshare.NewStored.decode s10
    let o ← core.result.Result.ok r2
    let r3 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s11 := alloc.vec.Vec.deref self.public.t
      let t0 ← upload.low_part s11
      ok (core.result.Result.Ok (late.Step.Store
        { table := self.public.table, share := share2, tags := val, t0 }))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        late.Step error.Abort.Insts.CoreConvertFromAbort residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      late.Step error.Abort.Insts.CoreConvertFromAbort residual

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::factors]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.factors_loop0.body
  (on_u : alloc.vec.Vec moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) on_u k
    let f1 ← projection.rounded_weight k
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f1
    let f3 ← moulin_core.field.F3.scale f f2
    let r ← draws.places.A
    let i ← r.start + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) factors i
    let factors1 := index_mut_back f3
    ok (cont (iter1, factors1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::factors]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.factors_loop0
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (on_u : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, factors1) => late.Late.factors_loop0.body on_u iter1 factors1)
    (iter, factors)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::factors]: loop body 2:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.factors_loop1_loop0.body
  (parts : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.F3)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) factors k
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.F3)) parts j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) v k
    let f2 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) factors k
    let factors1 := index_mut_back f2
    ok (cont (iter1, factors1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::factors]: loop 2:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.factors_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (parts : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.F3)) (j : Std.Usize)
  :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, factors1) => late.Late.factors_loop1_loop0.body parts j iter1
      factors1)
    (iter, factors)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::factors]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.factors_loop1.body
  (parts : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.F3))
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some j =>
    let factors1 ←
      late.Late.factors_loop1_loop0
        { start := 0#usize, «end» := layout.LONG_MASKS } factors parts j
    ok (cont (iter1, factors1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::factors]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.factors_loop1
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (parts : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.F3)) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, factors1) => late.Late.factors_loop1.body parts iter1
      factors1)
    (iter, factors)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::factors]: loop body 3:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.factors_loop2.body
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize) (constant : moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F3)
    moulin_core.field.F3)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constant)
  | some k =>
    let i ← claims.BARE_AT
    let i1 ← i + k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) factors i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v k
    let f2 ← moulin_core.field.F3.scale f f1
    let constant1 ←
      moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add constant f2
    ok (cont (iter1, constant1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::factors]: loop 3:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.factors_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (constant : moulin_core.field.F3) :
  Result moulin_core.field.F3
  := do
  loop
    (fun (iter1, constant1) => late.Late.factors_loop2.body v factors iter1
      constant1)
    (iter, constant)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::factors]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.factors
  (self : late.Late) (weights : Slice moulin_core.field.F3) :
  Result (core.result.Result ((alloc.vec.Vec moulin_core.field.F3) ×
    moulin_core.field.F3) error.Abort)
  := do
  let factors ←
    alloc.vec.from_elem moulin_core.field.F3.Insts.CoreCloneClone
      moulin_core.field.F3.ZERO layout.LONG_MASKS
  let r ← late.Late.matrix self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← 2#usize * draws.places.PROJECTION
    let i1 ← 2#usize + i
    let lengths ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.F3) weights { start := 2#usize, «end» := i1 }
    let i2 ← 2#usize * draws.places.PROJECTION
    let i3 ← 2#usize + i2
    let digits ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.F3)
        weights { start := i3 }
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.field.F3)
        lengths { «end» := draws.places.PROJECTION }
    let r1 ← draws.places.BARE_M
    let r2 ← draws.places.BARE_M
    let i4 ← r1.end - r2.start
    let on_m ← projection.Projection.transposed_wide val s i4
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.F3)
        lengths { start := draws.places.PROJECTION }
    let on_u ← projection.Projection.transposed_wide val s1 draws.places.GAMMA
    let i5 ← draws.places.SECRETS
    let i6 ← claims.BARE_AT
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.F3) factors { start := i5, «end» := i6 }
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.field.F3)
        weights { «end» := 2#usize }
    let s4 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.F3.Insts.CoreMarkerCopy s2 s3
    let factors1 := index_mut_back s4
    let r3 ← draws.places.BARE_M
    let i7 ← claims.BARE_AT
    let i8 ← i7 + r3.start
    let r4 ← draws.places.BARE_M
    let i9 ← claims.BARE_AT
    let i10 ← i9 + r4.end
    let (s5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.F3) factors1 { start := i8, «end» := i10 }
    let s6 := alloc.vec.Vec.deref on_m
    let s7 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.F3.Insts.CoreMarkerCopy s5 s6
    let factors2 := index_mut_back1 s7
    let r5 ← draws.places.BARE_M2
    let i11 ← claims.BARE_AT
    let i12 ← i11 + r5.start
    let r6 ← draws.places.BARE_M3
    let i13 ← claims.BARE_AT
    let i14 ← i13 + r6.end
    let (s8, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.F3) factors2 { start := i12, «end» := i14 }
    let s9 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.F3.Insts.CoreMarkerCopy s8 lengths
    let factors3 := index_mut_back2 s9
    let r7 ← draws.places.BARE_N
    let i15 ← claims.BARE_AT
    let i16 ← i15 + r7.start
    let r8 ← draws.places.BARE_N
    let i17 ← claims.BARE_AT
    let i18 ← i17 + r8.end
    let (s10, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.F3) factors3 { start := i16, «end» := i18 }
    let s11 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.F3.Insts.CoreMarkerCopy s10 digits
    let factors4 := index_mut_back3 s11
    let r9 ← draws.places.BARE_GAMMA
    let i19 ← claims.BARE_AT
    let i20 ← i19 + r9.start
    let r10 ← draws.places.BARE_GAMMA
    let i21 ← claims.BARE_AT
    let i22 ← i21 + r10.end
    let (s12, index_mut_back4) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.F3) factors4 { start := i20, «end» := i22 }
    let s13 := alloc.vec.Vec.deref on_u
    let s14 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.F3.Insts.CoreMarkerCopy s12 s13
    let factors5 := index_mut_back4 s14
    let factors6 ←
      late.Late.factors_loop0 { start := 0#usize, «end» := draws.places.GAMMA }
        factors5 on_u
    let parts ← claims.all_factors self.public val digits
    let i23 := alloc.vec.Vec.len parts
    let factors7 ←
      late.Late.factors_loop1 { start := 0#usize, «end» := i23 } factors6 parts
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) on_u 0#usize
    let f1 ← projection.centre
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f1
    let constant ← moulin_core.field.F3.scale f f2
    let i24 ← draws.places.BARE
    let constant1 ←
      late.Late.factors_loop2 { start := 0#usize, «end» := i24 } self.shift
        factors7 constant
    ok (core.result.Result.Ok (factors7, constant1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec moulin_core.field.F3) × moulin_core.field.F3)
      (core.convert.FromSame error.Abort) residual

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::commit]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.commit_loop.body
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (weights : alloc.vec.Vec moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize) (value : moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F3)
    moulin_core.field.F3)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) weights i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let f2 ← moulin_core.field.F3.scale f f1
    let value1 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add value f2
    ok (cont (iter1, value1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::commit]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.commit_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (weights : alloc.vec.Vec moulin_core.field.F3) (value : moulin_core.field.F3)
  :
  Result moulin_core.field.F3
  := do
  loop
    (fun (iter1, value1) => late.Late.commit_loop.body v weights iter1 value1)
    (iter, value)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::commit]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.commit
  (self : late.Late) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result late.Step error.Abort) × late.Late)
  := do
  let p ← late.Late.sizes self
  let i ← late.FORMS
  let i1 ← i - draws.places.DIGITS
  let sums ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) self.forms { start := i1 }
  let (t, n) := p
  let s ← claims.Public.coin self.public 2#usize
  let r ← draws.places.OK
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
      self.opened r
  let v ← late.lists landed n
  let s2 := alloc.vec.Vec.deref v
  let fit ← claims.shares_fit self.public.sid s sums s1 s2 t
  let r1 ← error.check error.Abort.FalseShares fit
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v1 ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let s3 := alloc.vec.Vec.deref v1
    let v2 ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
        self.public.omega s3
    let s4 ← claims.Public.coin { self.public with omega := v2 } 3#usize
    let i2 ← late.FORMS
    let i3 ← 3#usize * i2
    let z ← hash.form_weights self.public.sid s4 i3
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let s5 := alloc.vec.Vec.deref v3
    let weights ← late.elements s5
    let s6 := alloc.vec.Vec.deref weights
    let r2 ←
      late.Late.factors
        { self with «public» := { self.public with omega := v2 } } s6
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (factors, constant) := val
      let i4 ← late.FORMS
      let value ←
        late.Late.commit_loop { start := 0#usize, «end» := i4 } self.forms
          weights moulin_core.field.F3.ZERO
      let (o, o1) := core.option.Option.take self.rows
      let r3 ← moulin_mpc.error.due o
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (long, small) := val1
        let s7 ← lift (Array.to_slice (Array.make 1#usize [ constant ]))
        let o2 ← moulin_mpc.mac.Rows.combine long factors s7
        let s8 ← lift (Array.to_slice value)
        let v4 ←
          alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s8
        let a := Array.repeat 16#usize moulin_core.field.F3.ZERO
        let s9 ← lift (Array.to_slice a)
        let o3 ← moulin_mpc.mac.Rows.elements small s9
        let v5 ←
          alloc.vec.CloneVec.clone moulin_core.field.Fp.Insts.CoreCloneClone v2
        let y ←
          lift (Std.Array.to_slice (Array.make 2#usize [ (o2, v4), (o3, v5) ] :
            Array (moulin_mpc.mac.Opening × (alloc.vec.Vec
            moulin_core.field.Fp)) 2#usize))
        let ret := alloc.slice.Slice.into_vec y
        let r4 ←
          moulin_mpc.check.MacCheck.commit self.channel self.coins
            rounds.CHECK_ECHOES ret
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (mac_check, round) := val2
          let c ←
            moulin_mpc.coins.Coins.erase self.coins moulin_mpc.coins.Key.Check
          late.Late.send
            {
              self
                with
                coins := c,
                rows := o1,
                «public» := { self.public with omega := v2 },
                projection := none,
                check := mac_check
            } round
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              late.Step error.Abort.Insts.CoreConvertFromAbort residual
          ok (r5,
            {
              self
                with
                rows := o1, «public» := { self.public with omega := v2 }
            })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            late.Step error.Abort.Insts.CoreConvertFromAbort residual
        ok (r4,
          { self with rows := o1, «public» := { self.public with omega := v2 }
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          late.Step (core.convert.FromSame error.Abort) residual
      ok (r3, { self with «public» := { self.public with omega := v2 } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        late.Step (core.convert.FromSame error.Abort) residual
    ok (r2, self)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::list]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.list_loop.body
  (listed : alloc.vec.Vec Std.U64)
  (fields : alloc.vec.Vec moulin_mpc.wire.Field) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.wire.Field) fields 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) f.entry i
    let i1 ← each * i
    let i2 ← i + 1#usize
    let i3 ← each * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        listed { start := i1, «end» := i3 }
    let list1 ← moulin_core.pack.Vector.write_words v list s
    ok (cont (iter1, list1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::list]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.list_loop
  (iter : core.ops.range.Range Std.Usize) (listed : alloc.vec.Vec Std.U64)
  (fields : alloc.vec.Vec moulin_mpc.wire.Field) (each : Std.Usize)
  (list : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, list1) => late.Late.list_loop.body listed fields each iter1
      list1)
    (iter, list)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::list]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.list
  (self : late.Late) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result late.Step error.Abort) × late.Late)
  := do
  let sums ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let s := alloc.vec.Vec.deref sums
  let s1 := alloc.vec.Vec.deref self.totals
  let (i, _) ← late.Late.sizes self
  let b ← claims.digit_sums_hold s s1 i
  let r ← error.check error.Abort.FalseClaim b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s2 := alloc.vec.Vec.deref sums
    let v ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
        self.forms s2
    let s3 ← claims.Public.coin self.public 2#usize
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.points
    let s4 := alloc.vec.Vec.deref v1
    let listed ← claims.listed self.public.sid s3 s4
    let fields ← rounds.of_all rounds.LIST
    let i1 ← claims.ON_SHARES
    let each ← i1 / graupel_fhe.opening.LIMBS
    let list ←
      late.Late.list_loop
        { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } listed fields
        each (alloc.vec.Vec.new Std.U8)
    let r1 ← late.Late.coin_share { self with forms := v } 3#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ list ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      late.Late.send_values { self with forms := v } val ret
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          late.Step (core.convert.FromSame error.Abort) residual
      ok (r2, { self with forms := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        late.Step (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::sum_digits]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.sum_digits_loop.body
  (parts : alloc.vec.Vec ((moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp)) × (alloc.vec.Vec Std.U64)))
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
    × Std.Usize) ((alloc.vec.Vec Std.U64) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, shares))
  | some j =>
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let (s1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
        (alloc.vec.Vec Std.U64))) parts j
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v2
    let s3 ← late.add_from s «at» s2
    let (s4, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
        (alloc.vec.Vec Std.U64))) parts j
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
    let i := alloc.vec.Vec.len v3
    let at1 ← «at» + i
    let (_, v4) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
        (alloc.vec.Vec Std.U64))) parts j
    let s5 := alloc.vec.Vec.deref v4
    let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v s5
    let v6 := deref_mut_back1 s3
    let shares1 := deref_mut_back v6
    ok (cont (iter1, v5, shares1, at1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::sum_digits]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.sum_digits_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize)
  (parts : alloc.vec.Vec ((moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp)) × (alloc.vec.Vec Std.U64))) :
  Result ((alloc.vec.Vec Std.U64) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, v1, shares1, at1) => late.Late.sum_digits_loop.body parts
      iter1 v1 shares1 at1)
    (iter, v, shares, «at»)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::sum_digits]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.sum_digits
  (self : late.Late) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result late.Step error.Abort) × late.Late)
  := do
  let v ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let s := alloc.vec.Vec.deref v
  let v1 ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
      self.public.omega s
  let r ←
    late.Late.values { self with «public» := { self.public with omega := v1 } }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
    let r1 ← draws.places.BARE_N
    let i ← claims.BARE_AT
    let i1 ← i + r1.start
    let r2 ← draws.places.BARE_N
    let i2 ← claims.BARE_AT
    let i3 ← i2 + r2.end
    let masks ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v2 { start := i1, «end» := i3 }
    let v3 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone masks
    let shares ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
    let r3 ←
      late.Late.matrix
        { self with «public» := { self.public with omega := v1 } }
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
      let s1 := alloc.vec.Vec.deref v4
      let parts ← claims.all_sums { self.public with omega := v1 } val1 s1
      let i4 := alloc.vec.Vec.len parts
      let (v5, shares1) ←
        late.Late.sum_digits_loop { start := 0#usize, «end» := i4 } self.totals
          shares 0#usize parts
      late.Late.send_values
        { self with «public» := { self.public with omega := v1 }, totals := v5
        } shares1 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          late.Step (core.convert.FromSame error.Abort) residual
      ok (r4, { self with «public» := { self.public with omega := v1 } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        late.Step (core.convert.FromSame error.Abort) residual
    ok (r1, { self with «public» := { self.public with omega := v1 } })

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::test_lengths]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.test_lengths_loop0_loop0.body
  (raise : Std.I128) (sums : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (self : late.Late) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × late.Late) late.Late)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) sums
        k
    let i1 ← lift (UScalar.hcast .I128 i)
    let i2 ← i1 - raise
    let v ← alloc.vec.Vec.push self.public.projected i2
    ok (cont (iter1,
      { self with «public» := { self.public with projected := v } }))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::test_lengths]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.test_lengths_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : late.Late) (raise : Std.I128)
  (sums : alloc.vec.Vec Std.U64) :
  Result late.Late
  := do
  loop
    (fun (iter1, self1) => late.Late.test_lengths_loop0_loop0.body raise sums
      iter1 self1)
    (iter, self)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::test_lengths]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.test_lengths_loop0.body
  (reply : Slice Std.U8) (forms : alloc.vec.Vec moulin_core.pack.Vector)
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : late.Late)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × late.Late ×
    Std.Usize) (late.Late × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «at»))
  | some b =>
    let i ← lift (UScalar.hcast .I128 t)
    let i1 ← projection.width b
    let i2 ← i1 - 1#u32
    let raise ← i <<< i2
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms b
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms b
    let i3 ← moulin_core.pack.Vector.len v1
    let i4 ← «at» + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) reply { start := «at», «end» := i4 }
    let sums ← moulin_core.pack.Vector.read_words v s
    let i5 := alloc.vec.Vec.len sums
    let self1 ←
      late.Late.test_lengths_loop0_loop0 { start := 0#usize, «end» := i5 } self
        raise sums
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms b
    let i6 ← moulin_core.pack.Vector.len v2
    let at1 ← «at» + i6
    ok (cont (iter1, self1, at1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::test_lengths]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.test_lengths_loop0
  (iter : core.ops.range.Range Std.Usize) (self : late.Late)
  (reply : Slice Std.U8) (forms : alloc.vec.Vec moulin_core.pack.Vector)
  (t : Std.Usize) («at» : Std.Usize) :
  Result (late.Late × Std.Usize)
  := do
  loop
    (fun (iter1, self1, at1) => late.Late.test_lengths_loop0.body reply forms t
      iter1 self1 at1)
    (iter, self, «at»)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::test_lengths]: loop body 2:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.test_lengths_loop1.body
  (tie : alloc.vec.Vec Std.I128) (iter : core.ops.range.Range Std.Usize)
  (p : claims.Public) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × claims.Public)
    claims.Public)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) tie
        k
    let i1 ← draws.places.GROUPS
    let i2 ← i1 * draws.places.PROJECTION
    let i3 ← i2 + k
    let (i4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        p.projected i3
    let i5 ← i4 + i
    let v := index_mut_back i5
    ok (cont (iter1, { p with projected := v }))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::test_lengths]: loop 2:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.test_lengths_loop1
  (iter : core.ops.range.Range Std.Usize) (p : claims.Public)
  (tie : alloc.vec.Vec Std.I128) :
  Result claims.Public
  := do
  loop
    (fun (iter1, p1) => late.Late.test_lengths_loop1.body tie iter1 p1)
    (iter, p)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::test_lengths]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.test_lengths
  (self : late.Late) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit error.Abort) × late.Late)
  := do
  let (r, self1) ← late.Late.receive_uploads self reply 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (t, _) ← late.Late.sizes self1
    let i ← projection.ALL_GROUPS
    let (self2, «at») ←
      late.Late.test_lengths_loop0 { start := 0#usize, «end» := i } self1 reply
        val t 0#usize
    let r1 ← draws.places.A
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
        self2.opened r1
    let v ← upload.gamma_opened s
    let s1 := alloc.vec.Vec.deref v
    let r2 ← draws.places.A
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
        self2.opened r2
    let tie ← projection.tie s1 s2
    let r3 ← late.Late.matrix self2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 := alloc.vec.Vec.deref tie
      let tie1 ← projection.Projection.of_integers val1 s3
      let p ←
        late.Late.test_lengths_loop1
          { start := 0#usize, «end» := draws.places.PROJECTION } self2.public
          tie1
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
          { start := «at» }
      let v1 ←
        moulin_core.pack.read_into
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s4 self2.forms
      let s5 := alloc.vec.Vec.deref p.projected
      let b ← projection.groups_short s5 t
      let r4 ← error.check error.Abort.LongErrors b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i1 ← 2#usize + draws.places.PROJECTION
        let s6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            moulin_core.field.Fp) v1 { start := 2#usize, «end» := i1 }
        let b1 ← projection.masks_short s6 t
        let r5 ← error.check error.Abort.LongMasks b1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i2 ← 2#usize + draws.places.PROJECTION
          let s7 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              moulin_core.field.Fp) v1 { start := i2 }
          let b2 ← projection.gamma_near s7 t
          let r6 ← error.check error.Abort.FarGamma b2
          ok (r6, { self2 with forms := v1, «public» := p })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame error.Abort) residual
          ok (r6, { self2 with forms := v1, «public» := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame error.Abort) residual
        ok (r5, { self2 with forms := v1, «public» := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
      ok (r4, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::distance]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.distance_loop.body
  (values : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (u : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some k =>
    let r ← draws.places.BARE_GAMMA
    let i ← claims.BARE_AT
    let i1 ← i + r.start
    let i2 ← i1 + k
    let f ← Slice.index_usize values i2
    let f1 ← projection.rounded_weight k
    let r1 ← draws.places.A
    let i3 ← r1.start + k
    let f2 ← Slice.index_usize values i3
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f3
    let u1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes u f4
    ok (cont (iter1, u1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::distance]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.distance_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (u : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, u1) => late.Late.distance_loop.body values iter1 u1)
    (iter, u)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::distance]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.distance
  (self : late.Late) (values : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp draws.places.GAMMA
  let u ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let u1 ←
    late.Late.distance_loop { start := 0#usize, «end» := draws.places.GAMMA }
      values u
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) u1
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v1 0#usize
  let f1 ← projection.centre
  let f2 ← late.Late.constant self f1
  let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f2
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) u1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v2 0#usize
  let v3 := index_mut_back f3
  ok (deref_mut_back v3)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::project]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.project_loop0.body
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v k
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let r ← draws.places.BARE_M2
    let i ← claims.BARE_AT
    let i1 ← i + r.start
    let i2 ← i1 + k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 k
    let v3 := index_mut_back f2
    let shares1 := deref_mut_back v3
    ok (cont (iter1, shares1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::project]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.project_loop0
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => late.Late.project_loop0.body values iter1 shares1)
    (iter, shares)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::project]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.project_loop1.body
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v k
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let r ← draws.places.BARE_M2
    let i ← claims.BARE_AT
    let i1 ← i + r.start
    let i2 ← i1 + k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 k
    let v3 := index_mut_back f2
    let shares1 := deref_mut_back v3
    ok (cont (iter1, shares1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::project]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.project_loop1
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => late.Late.project_loop1.body values iter1 shares1)
    (iter, shares)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::project]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.project
  (self : late.Late) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result late.Step error.Abort) × late.Late)
  := do
  let v ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let s := alloc.vec.Vec.deref v
  let v1 ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
      self.public.omega s
  let s1 ← claims.Public.coin { self.public with omega := v1 } 1#usize
  let matrix ← projection.Projection.new self.public.sid s1
  let (o, o1) := core.option.Option.take self.own
  match o with
  | none =>
    let r ←
      late.Late.values
        { self with own := o1, «public» := { self.public with omega := v1 } }
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
      let r1 ← draws.places.BARE_M
      let i ← claims.BARE_AT
      let i1 ← i + r1.start
      let r2 ← draws.places.BARE_M
      let i2 ← claims.BARE_AT
      let i3 ← i2 + r2.end
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) v2 { start := i1, «end» := i3 }
      let v3 ← projection.Projection.of_values matrix s2
      let shares ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
      let s3 := alloc.vec.Vec.deref v4
      let s4 ←
        late.Late.distance
          { self with own := o1, «public» := { self.public with omega := v1 } }
          s3
      let v5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
      let s5 := alloc.vec.Vec.deref v5
      let v6 ← projection.Projection.of_values matrix s5
      let s6 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v6
      let v7 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s6
      let s7 := alloc.vec.Vec.deref v7
      let shares1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares s7
      let i4 ← 2#usize * draws.places.PROJECTION
      let shares2 ←
        late.Late.project_loop0 { start := 0#usize, «end» := i4 } val shares1
      let v8 ← late.padded self.channel self.round shares2
      let s8 := alloc.vec.Vec.deref v8
      let message ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
          Std.U8) s8
      let s9 := alloc.vec.Vec.deref message
      ct.open_slice core.marker.CopyU8 s9
      ok (core.result.Result.Ok (late.Step.Send message),
        {
          self
            with
            own := o1,
            «public» := { self.public with omega := v1 },
            projection := (some matrix)
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          late.Step (core.convert.FromSame error.Abort) residual
      ok (r1,
        { self with own := o1, «public» := { self.public with omega := v1 } })
  | some own =>
    let r ← late.Own.projected own matrix
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        late.Late.values
          { self with own := o1, «public» := { self.public with omega := v1 } }
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val1
        let r2 ← draws.places.BARE_M
        let i ← claims.BARE_AT
        let i1 ← i + r2.start
        let r3 ← draws.places.BARE_M
        let i2 ← claims.BARE_AT
        let i3 ← i2 + r3.end
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            moulin_core.field.Fp) v2 { start := i1, «end» := i3 }
        let v3 ← projection.Projection.of_values matrix s2
        let shares ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val1
        let s3 := alloc.vec.Vec.deref v4
        let s4 ←
          late.Late.distance
            { self with own := o1, «public» := { self.public with omega := v1 }
            } s3
        let v5 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
        let s5 := alloc.vec.Vec.deref v5
        let v6 ← projection.Projection.of_values matrix s5
        let s6 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v6
        let v7 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s6
        let s7 := alloc.vec.Vec.deref v7
        let shares1 ←
          moulin_core.secret.SecretVec.extend_from_slice
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares s7
        let i4 ← 2#usize * draws.places.PROJECTION
        let shares2 ←
          late.Late.project_loop1 { start := 0#usize, «end» := i4 } val1
            shares1
        let v8 ← late.padded self.channel self.round shares2
        let s8 := alloc.vec.Vec.deref v8
        let message ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val s8
        let s9 := alloc.vec.Vec.deref message
        ct.open_slice core.marker.CopyU8 s9
        ok (core.result.Result.Ok (late.Step.Send message),
          {
            self
              with
              own := o1,
              «public» := { self.public with omega := v1 },
              projection := (some matrix)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            late.Step (core.convert.FromSame error.Abort) residual
        ok (r2,
          { self with own := o1, «public» := { self.public with omega := v1 } })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          late.Step (core.convert.FromSame error.Abort) residual
      ok (r1,
        { self with own := o1, «public» := { self.public with omega := v1 } })

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::add_rows]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.add_rows_loop.body
  (forms : Slice moulin_core.pack.Vector) (reply : Slice Std.U8)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (jobs : alloc.vec.Vec (Array Std.Usize 3#usize))
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some some1 =>
    let «from» ← late.LIMBS_AT_ONCE * some1
    let i ← some1 + 1#usize
    let most ← late.LIMBS_AT_ONCE * i
    let i1 := alloc.vec.Vec.len jobs
    let «to» ← if most < i1
               then ok most
               else ok (alloc.vec.Vec.len jobs)
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.pack.Vector) forms { start := «from», «end» := «to» }
    let s1 := alloc.vec.Vec.deref rows
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.Usize 3#usize)) jobs { start := «from», «end» := «to» }
    let v1 ← late.add_limbs v s reply s1 s2
    ok (cont (iter1, v1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::add_rows]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.add_rows_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (forms : Slice moulin_core.pack.Vector) (reply : Slice Std.U8)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (jobs : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => late.Late.add_rows_loop.body forms reply rows jobs
      iter1 v1)
    (iter, v)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::add_rows]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.add_rows
  (self : late.Late) (forms : Slice moulin_core.pack.Vector)
  (reply : Slice Std.U8) :
  Result late.Late
  := do
  let seed := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.public.table { «end» := graupel.table.SEED }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let s3 := alloc.vec.Vec.deref self.opened
  let r ← draws.places.A
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
      self.opened r
  let v ← upload.gamma_opened s4
  let s5 := alloc.vec.Vec.deref v
  let seed1 := to_slice_mut_back s2
  let s6 ←
    lift (Array.to_slice
      (Std.Array.empty (zeroize.Zeroizing (alloc.vec.Vec Std.I64))))
  let rows ← upload.rows s3 s5 seed1 s6
  let p ← late.jobs forms
  let r1 ← draws.places.S
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
      self.opened r1
  let t_own ← upload.t_part self.public.rho s7
  let (jobs, «at») := p
  let i := alloc.vec.Vec.len jobs
  let last ← Slice.index_usize forms i
  let i1 ← moulin_core.pack.Vector.len last
  let i2 ← «at» + i1
  let s8 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) reply { start := «at», «end» := i2 }
  let s9 := alloc.vec.Vec.deref t_own
  let v1 ← late.added last s8 s9
  let s10 := alloc.vec.Vec.deref v1
  let v2 ← upload.narrow s10
  let i3 ← moulin_core.pack.len forms
  let v3 ← alloc.vec.Vec.reserve Global self.public.table i3
  let i4 := alloc.vec.Vec.len jobs
  let i5 ← core.num.Usize.div_ceil i4 late.LIMBS_AT_ONCE
  let v4 ←
    late.Late.add_rows_loop { start := 0#usize, «end» := i5 } v3 forms reply
      rows jobs
  ok { self with «public» := { self.public with table := v4, t := v2 } }

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::coming]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.coming_loop.body
  (self : late.Late) (t : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some «from» =>
    let b ← rounds.travels «from» self.channel.place t n
    let i ← lift (UScalar.cast_fromBool .Usize b)
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::coming]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.coming_loop
  (self : late.Late) (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (n : Std.Usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => late.Late.coming_loop.body self t n iter1 count1)
    (iter, count)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::coming]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.coming (self : late.Late) : Result Std.Usize := do
  let (t, n) ← late.Late.sizes self
  late.Late.coming_loop self { start := 0#usize, «end» := t } t n 0#usize

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::assemble]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.assemble_loop.body
  (ring : graupel_fhe.opening.Ring) («private» : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : late.Late)
  (done1 : core.result.Result Unit moulin_mpc.error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × late.Late ×
    (core.result.Result Unit moulin_mpc.error.Abort)) (late.Late ×
    (core.result.Result Unit moulin_mpc.error.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, done1))
  | some k =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.points
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← rounds.POINT_BYTES
    let i1 ← i * k
    let i2 ← k + 1#usize
    let i3 ← rounds.POINT_BYTES
    let i4 ← i3 * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) «private» { start := i1, «end» := i4 }
    let (done2, s2) ← late.add_point done1 ring s s1
    let v1 := deref_mut_back1 s2
    let z := deref_mut_back v1
    ok (cont (iter1, { self with points := z }, done2))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::assemble]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.assemble_loop
  (iter : core.ops.range.Range Std.Usize) (self : late.Late)
  (ring : graupel_fhe.opening.Ring)
  (done1 : core.result.Result Unit moulin_mpc.error.Abort)
  («private» : Slice Std.U8) :
  Result (late.Late × (core.result.Result Unit moulin_mpc.error.Abort))
  := do
  loop
    (fun (iter1, self1, done2) => late.Late.assemble_loop.body ring «private»
      iter1 self1 done2)
    (iter, self, done1)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::assemble]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.assemble
  (self : late.Late) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit error.Abort) × late.Late)
  := do
  let coming ← late.Late.coming self
  let ring ← graupel_fhe.opening.Ring.new
  let i ← rounds.POINT_BYTES
  let i1 ← i * coming
  let (r, self1) ← late.Late.receive_uploads self reply i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := Slice.len reply
    let i3 ← rounds.POINT_BYTES
    let i4 ← i3 * coming
    let i5 ← i2 - i4
    let «private» ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
        { start := i5 }
    let (self2, done1) ←
      late.Late.assemble_loop { start := 0#usize, «end» := coming } self1 ring
        (core.result.Result.Ok ()) «private»
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch done1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref val
      let self3 ← late.Late.add_rows self2 s reply
      match self3.trial with
      | none =>
        let s1 := alloc.vec.Vec.deref self3.public.table
        let hash1 ← ext.table_hash s1
        ok (core.result.Result.Ok (), { self3 with table_hash := hash1 })
      | some most =>
        let s1 := alloc.vec.Vec.deref self3.public.table
        let r1 ← upload.trial_block s1 most
        match r1 with
        | core.result.Result.Ok hash1 =>
          ok (core.result.Result.Ok (), { self3 with table_hash := hash1 })
        | core.result.Result.Err abort =>
          ok (core.result.Result.Err (error.Abort.Table abort), self3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit error.Abort.Insts.CoreConvertFromAbort residual
      ok (r1, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::stream]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.stream
  (self : late.Late) (label : Slice Std.U8) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let other ← late.Late.other self «from» «to»
  let s ← moulin_mpc.channel.Channel.key self.channel other
  let i ← «from» + 1#usize
  let i1 ← «to» + 1#usize
  let i2 ← rounds.POINT
  hash.point label s self.channel.sid i i1 self.channel.digest i2

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::send_point]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.send_point
  (self : late.Late) (ring : graupel_fhe.opening.Ring) («to» : Std.Usize)
  (points : Slice Std.U8)
  (values : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (message : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (t, n) ← late.Late.sizes self
  let b ← rounds.travels self.channel.place «to» t n
  if b
  then
    let i ← «to» + 1#usize
    let v ← claims.weights_at points i
    let s := alloc.vec.Vec.deref v
    let point ← graupel_fhe.opening.Ring.combine ring values s
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) point
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let z ← late.Late.stream self hash.label.ENCRYPT self.channel.place «to»
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 := alloc.vec.Vec.deref v2
    let s3 ← graupel_fhe.opening.Ring.add ring s1 s2
    let v3 := deref_mut_back1 s3
    let point1 := deref_mut_back v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) point1
    let s4 := alloc.vec.Vec.deref v4
    let z1 ← graupel.sharing.write s4
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z1
    let s5 := alloc.vec.Vec.deref v5
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message s5
  else ok message

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::send_points]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.send_points_loop.body
  (self : late.Late) (ring : graupel_fhe.opening.Ring) (points : Slice Std.U8)
  (values : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (iter : core.ops.range.Range Std.Usize) (message : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some «to» =>
    let message1 ← late.Late.send_point self ring «to» points values message
    ok (cont (iter1, message1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::send_points]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.send_points_loop
  (iter : core.ops.range.Range Std.Usize) (self : late.Late)
  (ring : graupel_fhe.opening.Ring) (points : Slice Std.U8)
  (values : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (message : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message1) => late.Late.send_points_loop.body self ring points
      values iter1 message1)
    (iter, message)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::send_points]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.send_points
  (self : late.Late) (ring : graupel_fhe.opening.Ring) (points : Slice Std.U8)
  (values : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (message : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (_, i) ← late.Late.sizes self
  late.Late.send_points_loop { start := 0#usize, «end» := i } self ring points
    values message

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::add_stream]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.add_stream
  (self : late.Late) («to» : Std.Usize) (points : alloc.vec.Vec Std.U8)
  (values : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))))
  := do
  let (t, n) ← late.Late.sizes self
  let b ← rounds.streamed self.channel.place «to» t n
  if b
  then
    let i ← lift (UScalar.cast .U8 «to»)
    let i1 ← i + 1#u8
    let points1 ← alloc.vec.Vec.push points i1
    let z ← late.Late.stream self hash.label.POINT self.channel.place «to»
    let values1 ← alloc.vec.Vec.push values z
    ok (points1, values1)
  else ok (points, values)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::nodes]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.nodes_loop.body
  (self : late.Late) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec Std.U8)
  (values : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
    ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, values))
  | some «to» =>
    let (points1, values1) ← late.Late.add_stream self «to» points values
    ok (cont (iter1, points1, values1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::nodes]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.nodes_loop
  (iter : core.ops.range.Range Std.Usize) (self : late.Late)
  (points : alloc.vec.Vec Std.U8)
  (values : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))))
  := do
  loop
    (fun (iter1, points1, values1) => late.Late.nodes_loop.body self iter1
      points1 values1)
    (iter, points, values)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::nodes]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.nodes
  (self : late.Late) (at_zero : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))))
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#u8 ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ at_zero ] : Array
      (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let (_, i) ← late.Late.sizes self
  late.Late.nodes_loop { start := 0#usize, «end» := i } self ret ret1

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::deal]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.deal
  (self : late.Late) (ring : graupel_fhe.opening.Ring) (own : late.Own)
  (message : alloc.vec.Vec Std.U8) :
  Result (late.Late × (alloc.vec.Vec Std.U8))
  := do
  let z ← late.Own.dealt own ring
  let (points, values) ← late.Late.nodes self z
  let s := alloc.vec.Vec.deref points
  let s1 := alloc.vec.Vec.deref values
  let message1 ← late.Late.send_points self ring s s1 message
  let s2 := alloc.vec.Vec.deref values
  let s3 := alloc.vec.Vec.deref points
  let i ← self.channel.place + 1#usize
  let v ← claims.weights_at s3 i
  let s4 := alloc.vec.Vec.deref v
  let kept ← graupel_fhe.opening.Ring.combine ring s2 s4
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.points
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) kept
  let s6 := alloc.vec.Vec.deref v2
  let s7 ← graupel_fhe.opening.Ring.add ring s5 s6
  let v3 := deref_mut_back1 s7
  let z1 := deref_mut_back v3
  ok ({ self with points := z1 }, message1)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::own_rows]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.own_rows_loop0.body
  (key : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (groups : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (own : late.Own)
  (errors : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  (done1 : core.result.Result Unit moulin_mpc.error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × late.Own ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I64))) ×
    (core.result.Result Unit moulin_mpc.error.Abort)) (late.Own ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I64))) ×
    (core.result.Result Unit moulin_mpc.error.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (own, errors, done1))
  | some r =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) groups r
    let i ← Array.index_usize a 0#usize
    let i1 ← i * draws.places.MAIN
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) groups r
    let i2 ← Array.index_usize a1 1#usize
    let i3 ← i2 * draws.places.OPENING
    let «at» ← i1 + i3
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) rows r
    let (done2, own1, errors1) ←
      late.Own.add_error own done1 errors key r r1 «at»
    ok (cont (iter1, own1, errors1, done2))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::own_rows]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.own_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (own : late.Own)
  (key : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (groups : alloc.vec.Vec (Array Std.Usize 2#usize))
  (errors : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  (done1 : core.result.Result Unit moulin_mpc.error.Abort) :
  Result (late.Own × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.I64))) × (core.result.Result Unit moulin_mpc.error.Abort))
  := do
  loop
    (fun (iter1, own1, errors1, done2) => late.Late.own_rows_loop0.body key
      rows groups iter1 own1 errors1 done2)
    (iter, own, errors, done1)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::own_rows]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.own_rows_loop1.body
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (formed : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (message : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) rows r
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) formed r
    let s := alloc.vec.Vec.deref v
    let message1 ← upload.write_row message r1 s
    ok (cont (iter1, message1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::own_rows]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.own_rows_loop1
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (formed : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (message : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message1) => late.Late.own_rows_loop1.body rows formed iter1
      message1)
    (iter, message)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::own_rows]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.own_rows
  (self : late.Late) (own : late.Own) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × late.Late ×
    late.Own)
  := do
  let r ←
    moulin_mpc.coins.Coins.impl.dither self.coins 0#u16 self.channel.digest
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
    let key ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v
    let (s, _) ← Array.index_mut_usize val 0#usize
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) key
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let (_, s2) ← moulin_core.hash.Stream.fill s s1
    let c ← moulin_mpc.coins.Coins.erase self.coins moulin_mpc.coins.Key.Dither
    let v2 := deref_mut_back1 s2
    let key1 := deref_mut_back v2
    let rows ← ext.rows_in_order
    let groups ← claims.groups
    let i ← draws.places.GROUPS
    let i1 ← i * draws.places.MAIN
    let v3 ← alloc.vec.from_elem core.clone.CloneI16 0#i16 i1
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes)) v3
    let i2 := alloc.vec.Vec.len rows
    let (own1, errors, done1) ←
      late.Late.own_rows_loop0 { start := 0#usize, «end» := i2 }
        { own with errors := z } key1 rows groups (alloc.vec.Vec.new
        (zeroize.Zeroizing (alloc.vec.Vec Std.I64))) (core.result.Result.Ok ())
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch done1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i3 := alloc.vec.Vec.len errors
      let i4 := alloc.vec.Vec.len rows
      massert (i3 = i4)
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) own1.secrets
      let s3 := alloc.vec.Vec.deref v4
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) own1.bare
      let r1 ← draws.places.BARE_GAMMA
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.I64) v5 r1
      let s5 := alloc.vec.Vec.deref errors
      let formed ← upload.rows s3 s4 seed s5
      let (t, n) ← late.Late.sizes { self with coins := c }
      let o ← rounds.of_uploaders rounds.UPLOAD
      let r2 ← moulin_mpc.error.due o
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s6 := alloc.vec.Vec.deref val1.entry
        let i5 ← moulin_core.pack.len s6
        let i6 ← n - t
        let i7 ← rounds.POINT_BYTES
        let i8 ← i7 * i6
        let i9 ← i5 + i8
        let message := alloc.vec.Vec.with_capacity Std.U8 i9
        let i10 := alloc.vec.Vec.len rows
        let message1 ←
          late.Late.own_rows_loop1 { start := 0#usize, «end» := i10 } rows
            formed message
        let v6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) own1.secrets
        let r3 ← draws.places.S
        let s7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.I64) v6 r3
        let v7 ← upload.t_part self.public.rho s7
        let s8 := alloc.vec.Vec.deref v7
        let v8 ← upload.widen s8
        let s9 := alloc.vec.Vec.deref v8
        let i11 ← graupel.fips.Q
        let message2 ← graupel.wire.write message1 s9 i11
        ok (core.result.Result.Ok message2, { self with coins := c }, own1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
            residual
        ok (r3, { self with coins := c }, own1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
          residual
      ok (r1, { self with coins := c }, own1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self, own)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_stream]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.take_stream
  (self : late.Late) (ring : graupel_fhe.opening.Ring) («from» : Std.Usize) :
  Result late.Late
  := do
  let (t, n) ← late.Late.sizes self
  let b ← rounds.streamed «from» self.channel.place t n
  if b
  then
    let point ←
      late.Late.stream self hash.label.POINT «from» self.channel.place
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.points
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) point
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← graupel_fhe.opening.Ring.add ring s s1
    let v2 := deref_mut_back1 s2
    let z := deref_mut_back v2
    ok { self with points := z }
  else
    let b1 ← rounds.travels «from» self.channel.place t n
    if b1
    then
      let pad ←
        late.Late.stream self hash.label.ENCRYPT «from» self.channel.place
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) self.points
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) pad
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← graupel_fhe.opening.Ring.subtract ring s s1
      let v2 := deref_mut_back1 s2
      let z := deref_mut_back v2
      ok { self with points := z }
    else ok self

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_opened]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.take_opened_loop0.body
  (values : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values k
    let i ← moulin_core.field.Fp.centred f
    let v1 ← alloc.vec.Vec.push v i
    ok (cont (iter1, v1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_opened]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.take_opened_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I64)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, v1) => late.Late.take_opened_loop0.body values iter1 v1)
    (iter, v)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_opened]: loop body 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.take_opened_loop1.body
  (values : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values k
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f
    let v1 ← alloc.vec.Vec.push v f1
    ok (cont (iter1, v1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_opened]: loop 1:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.take_opened_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, v1) => late.Late.take_opened_loop1.body values iter1 v1)
    (iter, v)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_opened]: loop body 2:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.take_opened_loop2.body
  (gamma : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let r ← draws.places.BARE_GAMMA
    let i ← r.start + k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) gamma
        k
    let f1 ← moulin_core.field.Fp.from_i64 i1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let r1 ← draws.places.BARE_GAMMA
    let i2 ← r1.start + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i2
    let v1 := index_mut_back f2
    ok (cont (iter1, v1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_opened]: loop 2:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.take_opened_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) (gamma : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, v1) => late.Late.take_opened_loop2.body gamma iter1 v1)
    (iter, v)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_opened]: loop body 3:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.take_opened_loop3.body
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (coin : Array Std.U64 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    12#usize)) (Array Std.U64 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coin)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v k
    let i ← moulin_core.field.Fp.value f
    let a ← Array.update coin k i
    ok (cont (iter1, a))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_opened]: loop 3:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.take_opened_loop3
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) (coin : Array Std.U64 12#usize) :
  Result (Array Std.U64 12#usize)
  := do
  loop
    (fun (iter1, coin1) => late.Late.take_opened_loop3.body v iter1 coin1)
    (iter, coin)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::take_opened]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.take_opened
  (self : late.Late) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (Array Std.U8 32#usize) error.Abort) × late.Late)
  := do
  let values ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let i ← draws.places.SECRETS
  let i1 ← claims.BARE_AT
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) values { start := i, «end» := i1 }
  let v ← alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v 0#usize
  let b ←
    moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f moulin_core.field.Fp.ONE
  let b1 : Bool ←
    if b
    then
      do
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v 1#usize
      moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f1
        moulin_core.field.Fp.ONE
    else ok false
  let r ← error.check error.Abort.KeyRefused b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 ← draws.places.SECRETS
    let v1 ←
      late.Late.take_opened_loop0 { start := 0#usize, «end» := i2 } self.opened
        values
    let i3 ← claims.BARE_AT
    let v2 ←
      late.Late.take_opened_loop1 { start := i3, «end» := layout.LONG_MASKS }
        self.shift values
    let r1 ← draws.places.A
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
        v1 r1
    let gamma ← upload.gamma_opened s1
    let v3 ←
      late.Late.take_opened_loop2
        { start := 0#usize, «end» := draws.places.GAMMA } v2 gamma
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) values { start := layout.LONG_MASKS }
    let v4 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s2
    let coin := Array.repeat 12#usize 0#u64
    let coin1 ←
      late.Late.take_opened_loop3 { start := 0#usize, «end» := claims.COIN } v4
        coin
    let i4 ← moulin_core.field.P
    let (rho, seed) ← upload.seeds coin1 i4
    let s3 ← lift (Array.to_slice seed)
    let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
    ok (core.result.Result.Ok seed,
      {
        self
          with
          opened := v1,
          shift := v3,
          forms := v,
          «public» := { self.public with omega := v4, rho, table := v5 }
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 32#usize) (core.convert.FromSame error.Abort) residual
    ok (r1, { self with forms := v })

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::upload]: loop body 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.late.Late.upload_loop.body
  (ring : graupel_fhe.opening.Ring) (iter : core.ops.range.Range Std.Usize)
  (self : late.Late) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × late.Late) late.Late)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some «from» =>
    let self1 ← late.Late.take_stream self ring «from»
    ok (cont (iter1, self1))

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::upload]: loop 0:
    Source: 'graupel/keygen/src/late.rs' -/
@[rust_loop]
def _root_.graupel_keygen.late.Late.upload_loop
  (iter : core.ops.range.Range Std.Usize) (self : late.Late)
  (ring : graupel_fhe.opening.Ring) :
  Result late.Late
  := do
  loop
    (fun (iter1, self1) => late.Late.upload_loop.body ring iter1 self1)
    (iter, self)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::upload]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.upload
  (self : late.Late) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result late.Step error.Abort) × late.Late)
  := do
  let (r, self1) ← late.Late.take_opened self landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ring ← graupel_fhe.opening.Ring.new
    let (i, _) ← late.Late.sizes self1
    let self2 ←
      late.Late.upload_loop { start := 0#usize, «end» := i } self1 ring
    let (o, o1) := core.option.Option.take self2.own
    match o with
    | none =>
      ok (core.result.Result.Ok late.Step.Listen, { self2 with own := o1 })
    | some own =>
      let (r1, self3, own1) ←
        late.Late.own_rows { self2 with own := o1 } own val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (self4, val2) ← late.Late.deal self3 ring own1 val1
        let s := alloc.vec.Vec.deref val2
        ct.open_slice core.marker.CopyU8 s
        ok (core.result.Result.Ok (late.Step.Send val2),
          { self4 with own := (some own1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            late.Step (core.convert.FromSame error.Abort) residual
        ok (r2, self3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        late.Step (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [graupel_keygen::late::{graupel_keygen::late::Late}::round]:
    Source: 'graupel/keygen/src/late.rs' -/
def _root_.graupel_keygen.late.Late.impl.round
  (self : late.Late) (reply : Slice Std.U8) :
  Result (core.result.Result ((Option late.Late) × late.Step) error.Abort)
  := do
  if self.round = rounds.UPLOAD
  then
    if self.round = rounds.UPLOAD
    then
      let (r, self1) ← late.Late.assemble self reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i ← self1.round + 1#usize
        let r1 ← late.Late.coin_share { self1 with round := i } 1#usize
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r2, self2) ←
            late.Late.send_values { self1 with round := i } val
              (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (some self2, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Option late.Late) × late.Step) (core.convert.FromSame
            error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Option late.Late) × late.Step) (core.convert.FromSame error.Abort)
          residual
    else
      let (r, self1) ← late.Late.test_lengths self reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i ← self1.round + 1#usize
        let r1 ← late.Late.coin_share { self1 with round := i } 2#usize
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r2, self2) ←
            late.Late.send_values { self1 with round := i } val
              (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (some self2, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Option late.Late) × late.Step) (core.convert.FromSame
            error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Option late.Late) × late.Step) (core.convert.FromSame error.Abort)
          residual
  else
    if self.round = rounds.PROJECT
    then
      if self.round = rounds.UPLOAD
      then
        let (r, self1) ← late.Late.assemble self reply
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i ← self1.round + 1#usize
          let r1 ← late.Late.coin_share { self1 with round := i } 1#usize
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (r2, self2) ←
              late.Late.send_values { self1 with round := i } val
                (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (some self2, val1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((Option late.Late) × late.Step) (core.convert.FromSame
                error.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Option late.Late) × late.Step) (core.convert.FromSame
            error.Abort) residual
      else
        let (r, self1) ← late.Late.test_lengths self reply
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i ← self1.round + 1#usize
          let r1 ← late.Late.coin_share { self1 with round := i } 2#usize
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (r2, self2) ←
              late.Late.send_values { self1 with round := i } val
                (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (some self2, val1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((Option late.Late) × late.Step) (core.convert.FromSame
                error.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Option late.Late) × late.Step) (core.convert.FromSame
            error.Abort) residual
    else
      let (r, c) ← moulin_mpc.channel.Channel.receive self.channel reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← self.round + 1#usize
        match i.val with
        | 24 =>
          let (r1, self1) ←
            late.Late.upload { self with channel := c, round := 24#usize } val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (some self1, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | 26 =>
          let (r1, self1) ←
            late.Late.project { self with channel := c, round := 26#usize } val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (some self1, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | 28 =>
          let (r1, self1) ←
            late.Late.sum_digits { self with channel := c, round := 28#usize }
              val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (some self1, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | 29 =>
          let (r1, self1) ←
            late.Late.list { self with channel := c, round := 29#usize } val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (some self1, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | 30 =>
          let (r1, self1) ←
            late.Late.commit { self with channel := c, round := 30#usize } val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (some self1, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | 31 =>
          let s ← lift (Array.to_slice (Std.Array.empty moulin_mpc.wire.Field))
          let (round, mc) ←
            moulin_mpc.check.MacCheck.impl.open self.check val s
          let (r1, self1) ←
            late.Late.send
              { self with channel := c, round := 31#usize, check := mc } round
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (some self1, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
        | _ =>
          let r1 ← late.Late.store { self with channel := c, round := i } val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (none, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Option late.Late) × late.Step) (core.convert.FromSame
              error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Option late.Late) × late.Step)
          error.Abort.Insts.CoreConvertFromAbort residual

end graupel_keygen
