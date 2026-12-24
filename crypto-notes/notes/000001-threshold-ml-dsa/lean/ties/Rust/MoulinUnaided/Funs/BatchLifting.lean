-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.Online
import Rust.MoulinUnaided.Funs.Placement
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::batch::lifting::scale_up]: loop body 1:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.lifting.scale_up_loop0_loop0.body
  (pad : Slice moulin_core.field.Fp) (lift1 : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let f ← Slice.index_usize x i
    let f1 ← Slice.index_usize pad i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 lift1
    let s ← Slice.update x i f3
    ok (cont (iter1, s))

/-- [moulin_unaided::batch::lifting::scale_up]: loop 1:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.lifting.scale_up_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (pad : Slice moulin_core.field.Fp) (lift1 : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => batch.lifting.scale_up_loop0_loop0.body pad lift1 iter1
      x1)
    (iter, x)

/-- [moulin_unaided::batch::lifting::scale_up]: loop body 0:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.lifting.scale_up_loop0.body
  (pad : Slice moulin_core.field.Fp) (params : moulin_core.params.Params)
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let i ← moulin_core.ntt.N * b
    let i1 ← moulin_core.ntt.N * b
    let i2 ← i1 + moulin_core.ntt.N
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) x
        { start := i, «end» := i2 }
    let s1 ← moulin_core.ntt.inverse s
    let i3 ← moulin_core.ntt.N * b
    let i4 ← moulin_core.params.Params.lift params i3
    let lift1 ← moulin_core.field.Fp.reduce i4
    let i5 ← moulin_core.ntt.N * b
    let i6 ← moulin_core.ntt.N * b
    let i7 ← i6 + moulin_core.ntt.N
    let x1 := index_mut_back s1
    let x2 ←
      batch.lifting.scale_up_loop0_loop0 { start := i5, «end» := i7 } x1 pad
        lift1
    ok (cont (iter1, x2))

/-- [moulin_unaided::batch::lifting::scale_up]: loop 0:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.lifting.scale_up_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (pad : Slice moulin_core.field.Fp) (params : moulin_core.params.Params) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => batch.lifting.scale_up_loop0.body pad params iter1 x1)
    (iter, x)

/-- [moulin_unaided::batch::lifting::scale_up]:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[reducible]
def _root_.moulin_unaided.batch.lifting.scale_up
  (x : Slice moulin_core.field.Fp) (pad : Slice moulin_core.field.Fp)
  (params : moulin_core.params.Params) :
  Result (Slice moulin_core.field.Fp)
  := do
  batch.lifting.scale_up_loop0
    { start := 0#usize, «end» := moulin_core.params.POLYNOMIALS } x pad params

/-- [moulin_unaided::batch::lifting::hide_commitment]: loop body 0:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.lifting.hide_commitment_loop0.body
  (rows : online.AttemptRows) (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (online.AttemptRows × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, x))
  | some n =>
    let f ← moulin_mpc.mac.Rows.mask rows.test 0#usize n
    let x1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes x f
    ok (cont (iter1, x1))

/-- [moulin_unaided::batch::lifting::hide_commitment]: loop 0:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.lifting.hide_commitment_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : online.AttemptRows)
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (online.AttemptRows × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, x1) => batch.lifting.hide_commitment_loop0.body rows iter1 x1)
    (iter, x)

/-- [moulin_unaided::batch::lifting::hide_commitment]: loop body 1:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.lifting.hide_commitment_loop1.body
  (dither : Slice Std.I64)
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let i1 ← Slice.index_usize dither i
    let i2 ← lift (IScalar.cast .I128 i1)
    let f1 ← moulin_core.lift.round_to_q f i2
    let y1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, y1))

/-- [moulin_unaided::batch::lifting::hide_commitment]: loop 1:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.lifting.hide_commitment_loop1
  (iter : core.ops.range.Range Std.Usize) (dither : Slice Std.I64)
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, y1) => batch.lifting.hide_commitment_loop1.body dither x iter1
      y1)
    (iter, y)

/-- [moulin_unaided::batch::lifting::hide_commitment]: loop body 2:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.lifting.hide_commitment_loop2.body
  (dither_2 : Slice Std.I64)
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) w
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x
    let i1 ← moulin_core.fips.LEN_L
    let i2 ← i1 + i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i2
    let i3 ← Slice.index_usize dither_2 i
    let i4 ← lift (IScalar.cast .I128 i3)
    let f2 ← moulin_core.lift.round_to_q f1 i4
    let f3 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f2
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) w
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v2 i
    let v3 := index_mut_back f3
    let w1 := deref_mut_back v3
    ok (cont (iter1, w1))

/-- [moulin_unaided::batch::lifting::hide_commitment]: loop 2:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.lifting.hide_commitment_loop2
  (iter : core.ops.range.Range Std.Usize) (dither_2 : Slice Std.I64)
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, w1) => batch.lifting.hide_commitment_loop2.body dither_2 x
      iter1 w1)
    (iter, w)

/-- [moulin_unaided::batch::lifting::hide_commitment]: loop body 3:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.lifting.hide_commitment_loop3.body
  (rows : online.AttemptRows)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (iter : core.ops.range.Range Std.Usize)
  (sent : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sent)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) w
    let i1 ← 2#usize * i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v i1
    let i2 ← moulin_core.lift.phase f
    let i3 ← lift (UScalar.cast .U64 i2)
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) w
    let i4 ← 2#usize * i
    let i5 ← i4 + 1#usize
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v1 i5
    let i6 ← moulin_core.lift.phase f1
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← i7 <<< 21#i32
    let packed ← lift (i3 ||| i8)
    let f2 ← moulin_core.field.Fp.reduce packed
    let i9 ← i / moulin_mpc.mac.KEYS
    let i10 ← i % moulin_mpc.mac.KEYS
    let f3 ← moulin_mpc.mac.Rows.mask rows.digits i9 i10
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
    let sent1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes sent f4
    ok (cont (iter1, sent1))

/-- [moulin_unaided::batch::lifting::hide_commitment]: loop 3:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.lifting.hide_commitment_loop3
  (iter : core.ops.range.Range Std.Usize) (rows : online.AttemptRows)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (sent : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, sent1) => batch.lifting.hide_commitment_loop3.body rows w
      iter1 sent1)
    (iter, sent)

/-- [moulin_unaided::batch::lifting::hide_commitment]:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
def _root_.moulin_unaided.batch.lifting.hide_commitment
  (params : moulin_core.params.Params) (a : moulin_core.fips.Matrix)
  (rows : online.AttemptRows) (zero_share : Slice moulin_core.field.Fp)
  (dither : Slice Std.I64) (dither_2 : Slice Std.I64) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let i := Slice.len zero_share
  massert (i = moulin_core.dist.COORDINATES)
  let i1 := Slice.len dither
  let i2 ← moulin_core.fips.LEN_L
  massert (i1 = i2)
  let i3 := Slice.len dither_2
  let i4 ← moulin_core.fips.LEN_K
  massert (i3 = i4)
  let v :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fp
      moulin_core.dist.COORDINATES
  let x ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let (rows1, x1) ←
    batch.lifting.hide_commitment_loop0
      { start := 0#usize, «end» := moulin_core.dist.COORDINATES } rows x
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← batch.lifting.scale_up s zero_share params
  let i5 ← moulin_core.fips.LEN_L
  let v2 := alloc.vec.Vec.with_capacity moulin_core.field.Fq i5
  let y ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v2
  let i6 ← moulin_core.fips.LEN_L
  let v3 := deref_mut_back1 s1
  let x2 := deref_mut_back v3
  let y1 ←
    batch.lifting.hide_commitment_loop1 { start := 0#usize, «end» := i6 }
      dither x2 y
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) y1
  let s2 := alloc.vec.Vec.deref v4
  let w ← moulin_core.fips.Matrix.times a s2
  let i7 ← moulin_core.fips.LEN_K
  let w1 ←
    batch.lifting.hide_commitment_loop2 { start := 0#usize, «end» := i7 }
      dither_2 x2 w
  let i8 ← online.PACKED
  let v5 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i8
  let sent ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
  let i9 ← online.PACKED
  let sent1 ←
    batch.lifting.hide_commitment_loop3 { start := 0#usize, «end» := i9 } rows1
      w1 sent
  ok (y1, sent1)

/-- [moulin_unaided::batch::lifting::attempt]: loop body 0:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.lifting.attempt_loop0.body
  (rows : online.AttemptRows) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (online.AttemptRows × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, x))
  | some n =>
    let f ← moulin_mpc.mac.Rows.tie rows.test 0#usize n
    let x1 ← alloc.vec.Vec.push x f
    ok (cont (iter1, x1))

/-- [moulin_unaided::batch::lifting::attempt]: loop 0:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.lifting.attempt_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : online.AttemptRows)
  (x : alloc.vec.Vec moulin_core.field.Fp) :
  Result (online.AttemptRows × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, x1) => batch.lifting.attempt_loop0.body rows iter1 x1)
    (iter, x)

/-- [moulin_unaided::batch::lifting::attempt]: loop body 1:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.lifting.attempt_loop1.body
  (x : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  («public» : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «public»)
  | some n =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) x n
    let f1 ← moulin_core.lift.round_to_q f 0#i128
    let public1 ← alloc.vec.Vec.push «public» f1
    ok (cont (iter1, public1))

/-- [moulin_unaided::batch::lifting::attempt]: loop 1:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.lifting.attempt_loop1
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec moulin_core.field.Fp)
  («public» : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, public1) => batch.lifting.attempt_loop1.body x iter1 public1)
    (iter, «public»)

/-- [moulin_unaided::batch::lifting::attempt]:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
def _root_.moulin_unaided.batch.lifting.attempt
  (params : moulin_core.params.Params) (rows : online.AttemptRows)
  (y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (sums : Slice moulin_core.field.Fp) :
  Result online.Attempt
  := do
  let x :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fp
      moulin_core.dist.COORDINATES
  let (rows1, x1) ←
    batch.lifting.attempt_loop0
      { start := 0#usize, «end» := moulin_core.dist.COORDINATES } rows x
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x1)
  let a := Array.repeat 2816#usize moulin_core.field.Fp.ZERO
  let s1 ← lift (Array.to_slice a)
  let s2 ← batch.lifting.scale_up s s1 params
  let «public» :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fq
      moulin_core.dist.COORDINATES
  let x2 := deref_mut_back s2
  let public1 ←
    batch.lifting.attempt_loop1
      { start := 0#usize, «end» := moulin_core.dist.COORDINATES } x2 «public»
  let v ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone sums
  ok { masked_w := v, «public» := public1, y, rows := rows1 }

/-- [moulin_unaided::batch::lifting::loaded]:
    Source: 'moulin/unaided/src/batch/lifting.rs' -/
def _root_.moulin_unaided.batch.lifting.loaded
  (key : moulin_core.fips.PublicKey) (params : moulin_core.params.Params)
  (d : Slice moulin_core.field.Fp) :
  Result online.Loaded
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) d { «end» := moulin_core.dist.COORDINATES }
  let slots ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut slots)
  let s2 ← moulin_core.ntt.forward_each s1
  let i ← moulin_core.dist.COORDINATES + placement.GRAM
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) d
      { start := moulin_core.dist.COORDINATES, «end» := i }
  let gram ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s3
  let pk ← moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone key
  let m ← moulin_core.fips.PublicKey.impl.matrix key
  let ot ← moulin_core.pick.OffsetTable.new m
  let slots1 := deref_mut_back s2
  ok { key := pk, table := ot, params, slots := slots1, gram }

end moulin_unaided
