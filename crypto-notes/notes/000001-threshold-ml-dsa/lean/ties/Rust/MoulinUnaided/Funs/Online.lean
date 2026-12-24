-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.Placement
import Rust.MoulinUnaided.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::online::PACKED]
    Source: 'moulin/unaided/src/online.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.online.PACKED : Result Std.Usize :=
  moulin_mpc.mac.KEYS * placement.DIGIT_ROWS

/-- [moulin_unaided::online::extension]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.extension
  (j : Std.Usize) : Result (Array moulin_core.field.Fp 3#usize) := do
  let j1 ← lift (UScalar.hcast .I64 j)
  let i ← j1 - 2#i64
  let i1 ← j1 - 3#i64
  let i2 ← i * i1
  let i3 ← i2 / 2#i64
  let f ← moulin_core.field.Fp.from_i64 i3
  let i4 ← j1 - 1#i64
  let i5 ← -. i4
  let i6 ← j1 - 3#i64
  let i7 ← i5 * i6
  let f1 ← moulin_core.field.Fp.from_i64 i7
  let i8 ← j1 - 1#i64
  let i9 ← j1 - 2#i64
  let i10 ← i8 * i9
  let i11 ← i10 / 2#i64
  let f2 ← moulin_core.field.Fp.from_i64 i11
  ok (Array.make 3#usize [ f, f1, f2 ])

/-- [moulin_unaided::online::gram_form]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.gram_form
  (params : moulin_core.params.Params) :
  Result moulin_core.statistic.Gram
  := do
  let b ←
    moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq params.key
      moulin_core.params.KeyDist.Fips204
  if b
  then ok moulin_core.statistic.Gram.ScaleFree
  else ok moulin_core.statistic.Gram.Scaled

/-- [moulin_unaided::online::POWERS]
    Source: 'moulin/unaided/src/online.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.online.POWERS : Result Std.Usize := placement.COVER_ROWS - 2#usize

/-- [moulin_unaided::online::{moulin_unaided::online::SentV}::pick]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.SentV.impl.pick
  (self : online.SentV) : Result moulin_core.pick.Pick := do
  ok self.pick

/-- [moulin_unaided::online::open_w]: loop body 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.open_w_loop.body
  (attempt : online.Attempt) (iter : core.ops.range.Range Std.Usize)
  (constants : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (online.Attempt × (alloc.vec.Vec
    moulin_core.field.F3)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (attempt, constants))
  | some r =>
    let s := alloc.vec.Vec.deref attempt.masked_w
    let f ← moulin_mpc.mac.element s r
    let constants1 ← alloc.vec.Vec.push constants f
    ok (cont (iter1, constants1))

/-- [moulin_unaided::online::open_w]: loop 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.open_w_loop
  (iter : core.ops.range.Range Std.Usize) (attempt : online.Attempt)
  (constants : alloc.vec.Vec moulin_core.field.F3) :
  Result (online.Attempt × (alloc.vec.Vec moulin_core.field.F3))
  := do
  loop
    (fun (iter1, constants1) => online.open_w_loop.body attempt iter1
      constants1)
    (iter, constants)

/-- [moulin_unaided::online::open_w]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.open_w
  (attempt : online.Attempt) :
  Result (online.SentW × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let constants :=
    alloc.vec.Vec.with_capacity moulin_core.field.F3 placement.DIGIT_ROWS
  let (attempt1, constants1) ←
    online.open_w_loop { start := 0#usize, «end» := placement.DIGIT_ROWS }
      attempt constants
  let s := alloc.vec.Vec.deref constants1
  let w ← moulin_mpc.mac.Rows.elements attempt1.rows.digits s
  let shares ← moulin_mpc.mac.Opening.shares w
  ok
    ({
       w,
       test := attempt1.rows.test,
       cells := attempt1.rows.cells,
       last :=
         {
           cover := attempt1.rows.cover,
           «public» := attempt1.public,
           y := attempt1.y
         }
     }, shares)

/-- [moulin_unaided::online::rounded_w]: loop body 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.rounded_w_loop.body
  (returned : Array moulin_core.field.Fp 768#usize)
  («public» : Slice moulin_core.field.Fq)
  (ay : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let i ← j / 2#usize
    let f ← Array.index_usize returned i
    let i1 ← moulin_core.field.Fp.value f
    let i2 ← j % 2#usize
    let i3 ← 21#usize * i2
    let digit ← i1 >>> i3
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) ay
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v j
    let i4 ← moulin_core.fips.LEN_L
    let i5 ← i4 + j
    let f2 ← Slice.index_usize «public» i5
    let f3 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f1 f2
    let i6 ← moulin_core.lift.phase f3
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← digit + i7
    let i9 ← lift (i8 &&& 16383#u64)
    let i10 ← lift (UScalar.cast .U16 i9)
    let w1 ← alloc.vec.Vec.push w i10
    ok (cont (iter1, w1))

/-- [moulin_unaided::online::rounded_w]: loop 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.rounded_w_loop
  (iter : core.ops.range.Range Std.Usize)
  (returned : Array moulin_core.field.Fp 768#usize)
  («public» : Slice moulin_core.field.Fq)
  (ay : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (w : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, w1) => online.rounded_w_loop.body returned «public» ay iter1
      w1)
    (iter, w)

/-- [moulin_unaided::online::rounded_w]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.rounded_w
  (returned : Array moulin_core.field.Fp 768#usize)
  (a : moulin_core.fips.Matrix) («public» : Slice moulin_core.field.Fq) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← moulin_core.fips.LEN_L
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fq) «public» { «end» := i }
  let ay ← moulin_core.fips.Matrix.times a s
  let i1 ← moulin_core.fips.LEN_K
  let w := alloc.vec.Vec.with_capacity Std.U16 i1
  let i2 ← moulin_core.fips.LEN_K
  online.rounded_w_loop { start := 0#usize, «end» := i2 } returned «public» ay
    w

/-- [moulin_unaided::online::test_form]: loop body 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.test_form_loop.body
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (plain : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (constant : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3) × moulin_core.field.Fp) ((alloc.vec.Vec
    moulin_core.field.F3) × moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (factors, constant))
  | some k =>
    let i ← moulin_core.statistic.GRAM
    let (constant1, iter2) ←
      if k >= i
      then
        do
        let i1 ← moulin_core.statistic.GRAM
        let i2 ← i1 + placement.GRAM
        let f ←
          if k < i2
          then
            do
            let f1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.field.Fp) plain k
            let i3 ← moulin_core.statistic.GRAM
            let i4 ← k - i3
            let f2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.field.Fp) v i4
            let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
            moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add constant f3
          else ok constant
        ok (f, iter1)
      else ok (constant, iter1)
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) plain k
    let f1 ← moulin_core.field.F3.of f
    let factors1 ← alloc.vec.Vec.push factors f1
    ok (cont (iter2, factors1, constant1))

/-- [moulin_unaided::online::test_form]: loop 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.test_form_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (plain : alloc.vec.Vec moulin_core.field.Fp)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (constant : moulin_core.field.Fp) :
  Result ((alloc.vec.Vec moulin_core.field.F3) × moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, factors1, constant1) => online.test_form_loop.body v plain
      iter1 factors1 constant1)
    (iter, factors, constant)

/-- [moulin_unaided::online::test_form]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.test_form
  (loaded : online.Loaded) (pick : moulin_core.pick.Pick) :
  Result ((alloc.vec.Vec moulin_core.field.F3) × moulin_core.field.F3)
  := do
  let g ← online.gram_form loaded.params
  let s := alloc.vec.Vec.deref loaded.slots
  let plain ← moulin_core.statistic.factors_on g loaded.params pick.c pick.cc s
  let i := alloc.vec.Vec.len plain
  let factors := alloc.vec.Vec.with_capacity moulin_core.field.F3 i
  let i1 := alloc.vec.Vec.len plain
  let (factors1, constant) ←
    online.test_form_loop { start := 0#usize, «end» := i1 } loaded.gram plain
      factors moulin_core.field.Fp.ZERO
  let f ← moulin_core.field.F3.of constant
  ok (factors1, f)

/-- [moulin_unaided::online::open_v]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.open_v
  (attempt : online.SentW) (loaded : online.Loaded)
  (mu : Array Std.U8 64#usize) (w : Array moulin_core.field.Fp 768#usize) :
  Result (Option (online.SentV × moulin_core.field.Fp))
  := do
  let m ← moulin_core.fips.PublicKey.impl.matrix loaded.key
  let s := alloc.vec.Vec.deref attempt.last.public
  let rounded ← online.rounded_w w m s
  let s1 := alloc.vec.Vec.deref rounded
  let o ← moulin_core.pick.pick loaded.table loaded.params.margin mu s1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (factors, constant) ← online.test_form loaded val
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ constant ]))
    let v ← moulin_mpc.mac.Rows.combine attempt.test factors s2
    let s3 ← moulin_mpc.mac.Opening.shares v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
    let share1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 0#usize
    let s4 ← lift (Array.to_slice w)
    let f ← moulin_mpc.mac.Opening.check attempt.w s4
    let s5 ← lift (Array.to_slice f)
    let v2 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s5
    let w_check ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    ok (some
      ({ w_check, v, cells := attempt.cells, pick := val, last := attempt.last
       }, share1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (online.SentV × moulin_core.field.Fp) residual

/-- [moulin_unaided::online::open_check]: loop body 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.open_check_loop.body
  (admitted : Array Bool 120#usize) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some j =>
    let b ← Array.index_usize admitted j
    if b
    then
      let f ← moulin_core.field.F3.ONE
      let factors1 ← alloc.vec.Vec.push factors f
      ok (cont (iter1, factors1))
    else
      let factors1 ← alloc.vec.Vec.push factors moulin_core.field.F3.ZERO
      ok (cont (iter1, factors1))

/-- [moulin_unaided::online::open_check]: loop 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.open_check_loop
  (iter : core.ops.range.Range Std.Usize) (admitted : Array Bool 120#usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, factors1) => online.open_check_loop.body admitted iter1
      factors1)
    (iter, factors)

/-- [moulin_unaided::online::open_check]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.open_check
  (attempt : online.SentV) (params : moulin_core.params.Params)
  (v : moulin_core.field.Fp) :
  Result (online.SentCheck × (moulin_core.secret.Secret (Array
    moulin_core.field.Fp 3#usize)))
  := do
  let admitted ← moulin_core.statistic.admitted params v
  let factors :=
    alloc.vec.Vec.with_capacity moulin_core.field.F3 moulin_core.dist.CELLS
  let factors1 ←
    online.open_check_loop
      { start := 0#usize, «end» := moulin_core.dist.CELLS } admitted factors
  let f ← moulin_core.field.F3.ONE
  let f1 ← moulin_core.field.F3.Insts.CoreOpsArithNegF3.neg f
  let s ← lift (Array.to_slice (Array.make 1#usize [ f1 ]))
  let accept ← moulin_mpc.mac.Rows.combine attempt.cells factors1 s
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) attempt.w_check
  let s1 := alloc.vec.Vec.deref v1
  let f2 ← moulin_mpc.mac.element s1 0#usize
  let s2 ←
    lift (Array.to_slice
      (Array.make 3#usize [
        v, moulin_core.field.Fp.ZERO, moulin_core.field.Fp.ZERO
        ]))
  let f3 ← moulin_mpc.mac.Opening.check attempt.v s2
  let f4 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add f2 f3
  let f5 ← moulin_mpc.mac.Opening.check_zero accept
  let delta ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add f4 f5
  let f6 ← moulin_mpc.mac.Rows.mask attempt.last.cover 0#usize 0#usize
  let f7 ← moulin_mpc.mac.Rows.mask attempt.last.cover 1#usize 0#usize
  let f8 ← moulin_mpc.mac.Rows.mask attempt.last.cover 2#usize 0#usize
  let f9 ←
    moulin_core.field.F3.Insts.CoreOpsArithSubF3F3.sub delta
      (Array.make 3#usize [ f6, f7, f8 ])
  let share1 ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 3#usize
      (zeroize.Zeroize.Blanket
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) f9
  ok ({ pick := attempt.pick, last := attempt.last }, share1)

/-- [moulin_unaided::online::cover_terms]: loop body 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.cover_terms_loop.body
  (returned : Array moulin_core.field.Fp 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (constants : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constants)
  | some r =>
    let i ← r + 1#usize
    let weights ← online.extension i
    let f ← Array.index_usize weights 0#usize
    let f1 ← Array.index_usize returned 0#usize
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f3 ← Array.index_usize weights 1#usize
    let f4 ← Array.index_usize returned 1#usize
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f5
    let f7 ← Array.index_usize weights 2#usize
    let f8 ← Array.index_usize returned 2#usize
    let f9 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f7 f8
    let f10 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f6 f9
    let f11 ← moulin_core.field.F3.of f10
    let constants1 ← alloc.vec.Vec.push constants f11
    ok (cont (iter1, constants1))

/-- [moulin_unaided::online::cover_terms]: loop 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.cover_terms_loop
  (iter : core.ops.range.Range Std.Usize)
  (returned : Array moulin_core.field.Fp 3#usize)
  (constants : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, constants1) => online.cover_terms_loop.body returned iter1
      constants1)
    (iter, constants)

/-- [moulin_unaided::online::cover_terms]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.cover_terms
  (cover : moulin_mpc.mac.Rows) (returned : Array moulin_core.field.Fp 3#usize)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3))
  := do
  let constants :=
    alloc.vec.Vec.with_capacity moulin_core.field.F3 placement.COVER_ROWS
  let constants1 ←
    online.cover_terms_loop { start := 0#usize, «end» := placement.COVER_ROWS }
      returned constants
  let s := alloc.vec.Vec.deref constants1
  let o ← moulin_mpc.mac.Rows.elements cover s
  moulin_mpc.mac.Opening.check_each o

/-- [moulin_unaided::online::add_powers]: loop body 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.add_powers_loop.body
  (j : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (run : Slice moulin_core.field.Fp) (term : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp) × moulin_core.field.Fp) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some g =>
    let f ← Slice.index_usize run g
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f term
    let s ← Slice.update run g f1
    let term1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul term j
    ok (cont (iter1, s, term1))

/-- [moulin_unaided::online::add_powers]: loop 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.add_powers_loop
  (iter : core.ops.range.Range Std.Usize) (run : Slice moulin_core.field.Fp)
  (j : moulin_core.field.Fp) (term : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, run1, term1) => online.add_powers_loop.body j iter1 run1
      term1)
    (iter, run, term)

/-- [moulin_unaided::online::add_powers]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.add_powers
  (run : Slice moulin_core.field.Fp) (j : moulin_core.field.Fp)
  (term : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len run
  online.add_powers_loop { start := 0#usize, «end» := i } run j term

/-- [moulin_unaided::online::add_cover]: loop body 1:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.add_cover_loop0_loop0.body
  (terms : Slice moulin_core.field.F3) (l : Std.Usize) («end» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (z : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some r =>
    let i ← online.POWERS
    let i1 ← i * l
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) z
        { start := i1, «end» }
    let i2 ← lift (UScalar.cast .U64 r)
    let i3 ← i2 + 1#u64
    let f ← moulin_core.field.Fp.reduce i3
    let f1 ← Slice.index_usize terms r
    let f2 ← Array.index_usize f1 l
    let s1 ← online.add_powers s f f2
    let z1 := index_mut_back s1
    ok (cont (iter1, z1))

/-- [moulin_unaided::online::add_cover]: loop 1:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.add_cover_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Slice moulin_core.field.Fp)
  (terms : Slice moulin_core.field.F3) (l : Std.Usize) («end» : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, z1) => online.add_cover_loop0_loop0.body terms l «end» iter1
      z1)
    (iter, z)

/-- [moulin_unaided::online::add_cover]: loop body 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.add_cover_loop0.body
  (terms : Slice moulin_core.field.F3) (iter : core.ops.range.Range Std.Usize)
  (z : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let i ← l + 1#usize
    let «end» ←
      if i < moulin_mpc.mac.KEYS
      then do
           let i1 ← l + 1#usize
           let i2 ← online.POWERS
           i2 * i1
      else moulin_core.fips.LEN_L
    let z1 ←
      online.add_cover_loop0_loop0
        { start := 0#usize, «end» := placement.COVER_ROWS } z terms l «end»
    ok (cont (iter1, z1))

/-- [moulin_unaided::online::add_cover]: loop 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.add_cover_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Slice moulin_core.field.Fp)
  (terms : Slice moulin_core.field.F3) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, z1) => online.add_cover_loop0.body terms iter1 z1)
    (iter, z)

/-- [moulin_unaided::online::add_cover]:
    Source: 'moulin/unaided/src/online.rs' -/
@[reducible]
def _root_.moulin_unaided.online.add_cover
  (z : Slice moulin_core.field.Fp) (terms : Slice moulin_core.field.F3) :
  Result (Slice moulin_core.field.Fp)
  := do
  online.add_cover_loop0 { start := 0#usize, «end» := moulin_mpc.mac.KEYS } z
    terms

/-- [moulin_unaided::online::respond]: loop body 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.respond_loop.body
  (r : online.Responder)
  (shift : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (iter : core.ops.range.Range Std.Usize)
  (z : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (online.Responder × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, z))
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) r.y
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) shift
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v1 i
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let i1 ← moulin_core.field.Fq.value f2
    let i2 ← lift (UScalar.cast .U64 i1)
    let f3 ← moulin_core.field.Fp.reduce i2
    let z1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes z f3
    ok (cont (iter1, z1))

/-- [moulin_unaided::online::respond]: loop 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.respond_loop
  (iter : core.ops.range.Range Std.Usize) (r : online.Responder)
  (shift : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (z : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (online.Responder × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, z1) => online.respond_loop.body r shift iter1 z1)
    (iter, z)

/-- [moulin_unaided::online::respond]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.respond
  (attempt : online.SentCheck) (returned : Array moulin_core.field.Fp 3#usize)
  (key_share : Array moulin_core.field.Fq 1280#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let c ← moulin_core.fips.Challenge.of attempt.pick.c
  let s ← lift (Array.to_slice key_share)
  let v ← moulin_core.fips.Challenge.times c s
  let shift ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v
  let i ← moulin_core.fips.LEN_L
  let v1 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let z ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let i1 ← moulin_core.fips.LEN_L
  let (r, z1) ←
    online.respond_loop { start := 0#usize, «end» := i1 } attempt.last shift z
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) z1
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s2 ← online.cover_terms r.cover returned
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v3
  let s4 ← online.add_cover s1 s3
  let v4 := deref_mut_back1 s4
  ok (deref_mut_back v4)

/-- [moulin_unaided::online::assemble]: loop body 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.assemble_loop0.body
  (r : online.Responder) (sums : Array moulin_core.field.Fp 1280#usize)
  (offset : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let f ← Array.index_usize sums i
    let i1 ← moulin_core.field.Fp.value f
    let f1 ← moulin_core.field.Fq.reduce i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        offset i
    let f2 ← moulin_core.field.Fq.from_i64 i2
    let f3 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f1 f2
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) r.public i
    let f5 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f3 f4
    let value ← moulin_core.field.Fq.value f5
    let i3 ← moulin_core.field.Q / 2#u32
    if value > i3
    then
      let i4 ← lift (UScalar.hcast .I64 value)
      let i5 ← lift (UScalar.hcast .I64 moulin_core.field.Q)
      let i6 ← i4 - i5
      let z1 ← alloc.vec.Vec.push z i6
      ok (cont (iter1, z1))
    else
      let i4 ← lift (UScalar.hcast .I64 value)
      let z1 ← alloc.vec.Vec.push z i4
      ok (cont (iter1, z1))

/-- [moulin_unaided::online::assemble]: loop 0:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.assemble_loop0
  (iter : core.ops.range.Range Std.Usize) (r : online.Responder)
  (sums : Array moulin_core.field.Fp 1280#usize)
  (offset : alloc.vec.Vec Std.I64) (z : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, z1) => online.assemble_loop0.body r sums offset iter1 z1)
    (iter, z)

/-- [moulin_unaided::online::assemble]: loop body 1:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.online.assemble_loop1.body
  (p : moulin_core.pick.Pick) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (moulin_core.pick.Pick × (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, w1))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) p.w1 i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let w11 ← alloc.vec.Vec.push w1 i2
    ok (cont (iter1, w11))

/-- [moulin_unaided::online::assemble]: loop 1:
    Source: 'moulin/unaided/src/online.rs' -/
@[rust_loop]
def _root_.moulin_unaided.online.assemble_loop1
  (iter : core.ops.range.Range Std.Usize) (p : moulin_core.pick.Pick)
  (w1 : alloc.vec.Vec Std.I64) :
  Result (moulin_core.pick.Pick × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, w11) => online.assemble_loop1.body p iter1 w11)
    (iter, w1)

/-- [moulin_unaided::online::assemble]:
    Source: 'moulin/unaided/src/online.rs' -/
def _root_.moulin_unaided.online.assemble
  (attempt : online.SentCheck) (key : moulin_core.fips.PublicKey)
  (mu : Array Std.U8 64#usize) (sums : Array moulin_core.field.Fp 1280#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let offset ← moulin_core.pick.Pick.impl.offset attempt.pick
  let i ← moulin_core.fips.LEN_L
  let z := alloc.vec.Vec.with_capacity Std.I64 i
  let i1 ← moulin_core.fips.LEN_K
  let w1 := alloc.vec.Vec.with_capacity Std.I64 i1
  let i2 ← moulin_core.fips.LEN_L
  let z1 ←
    online.assemble_loop0 { start := 0#usize, «end» := i2 } attempt.last sums
      offset z
  let i3 ← moulin_core.fips.LEN_K
  let (p, w11) ←
    online.assemble_loop1 { start := 0#usize, «end» := i3 } attempt.pick w1
  let s := alloc.vec.Vec.deref z1
  let s1 := alloc.vec.Vec.deref w11
  moulin_core.fips.PublicKey.signature key mu p.ctilde s s1

end moulin_unaided
