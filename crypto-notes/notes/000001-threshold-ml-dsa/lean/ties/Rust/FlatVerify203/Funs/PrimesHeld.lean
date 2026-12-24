-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Fp
import Rust.FlatVerify203.Funs.Fq
import Rust.FlatVerify203.Funs.Lib
import Rust.FlatVerify203.Funs.Mldsa
import Rust.FlatVerify203.Funs.Pins
import Rust.FlatVerify203.Funs.Planes
import Rust.FlatVerify203.Funs.Primes
import Rust.FlatVerify203.Funs.Run
import Rust.FlatVerify203.Funs.SidesPlain
import Rust.FlatVerify203.Funs.StatementHeld
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::primes::held::{aggregate_flat_verify_203::primes::held::Sides}::require]:
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
def _root_.aggregate_flat_verify_203.primes.held.Sides.require
  (self : primes.held.Sides) (ring_rows : fq.F) (digest_rows : fp.Fp) :
  Result (core.result.Result Unit Refusal)
  := do
  let b ← fq.F.Insts.CoreCmpPartialEqF.eq ring_rows self.ring_want
  let r ← need b check.Check.RowsOverF
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let f ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul self.side digest_rows
    let b1 ← fp.Fp.Insts.CoreCmpPartialEqFp.eq f self.digest_claim
    need b1 check.Check.RowsOverFp
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_203::primes::held::fits]:
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
def _root_.aggregate_flat_verify_203.primes.held.fits
  (st : statement.held.Statement) (r : primes.Rounds) : Result Bool := do
  let i := alloc.vec.Vec.len r.transform
  let ring : Bool ←
    if i = primes.COEFFICIENT_BITS
    then
      let i1 := alloc.vec.Vec.len r.ring.coefficient
      ok (i1 = primes.COEFFICIENT_BITS)
    else ok false
  let i1 := alloc.vec.Vec.len r.digit
  let digest : Bool ←
    if i1 >= primes.DIGIT_BITS
    then
      let i2 := alloc.vec.Vec.len r.digest.coefficient
      ok (i2 = primes.COEFFICIENT_BITS)
    else ok false
  if ring
  then if digest
       then ok true
       else let b ← pins.Pin.digested st.pin
            ok (¬ b)
  else ok false

/-- [aggregate_flat_verify_203::primes::held::ring_want]:
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
def _root_.aggregate_flat_verify_203.primes.held.ring_want
  (form : pins.Form) (claim : fq.F) (x : primes.held.OverRing) :
  Result ((alloc.vec.Vec fq.F) × fq.F)
  := do
  let a0 ← Array.index_usize x.keys 0#usize
  let a1 ← Array.index_usize x.keys 1#usize
  let a2 ← Array.index_usize x.keys 2#usize
  let a3 ← Array.index_usize x.keys 3#usize
  let a4 ← Array.index_usize x.keys 4#usize
  let t1 ← Array.index_usize x.keys 5#usize
  let a5 ← fq.F.Insts.CoreOpsArithSubFF.sub fq.F.ZERO t1
  let minus_sum ← fq.F.Insts.CoreOpsArithSubFF.sub fq.F.ZERO x.sum
  let weights1 ←
    primes.ring_weights form
      (Array.make 7#usize [ a0, a1, a2, a3, a4, a5, minus_sum ])
  let i := alloc.vec.Vec.len weights1
  let i1 ← i - mldsa.K
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F)
      weights1 { start := i1 }
  let last ← primes.total s
  let «public» ←
    match form with
    | pins.Form.Whole => fq.F.Insts.CoreOpsArithMulFF.mul last x.set
    | pins.Form.Half =>
      do
      let f ← Array.index_usize x.clear 0#usize
      let f1 ← fq.F.Insts.CoreOpsArithMulFF.mul a5 f
      let f2 ← Array.index_usize x.clear 1#usize
      let i2 ← primes.W1_STEP
      let f3 ← fq.F.scale f2 i2
      let f4 ← fq.F.Insts.CoreOpsArithMulFF.mul minus_sum f3
      let f5 ← fq.F.Insts.CoreOpsArithAddFF.add f1 f4
      let f6 ← fq.F.scale x.set planes.U_OFFSET
      let f7 ← fq.F.Insts.CoreOpsArithMulFF.mul last f6
      fq.F.Insts.CoreOpsArithSubFF.sub f5 f7
  let f ← fq.F.scale x.set planes.Z_OFFSET
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice fq.F)
      weights1 { «end» := mldsa.L }
  let f1 ← primes.total s1
  let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
  let f3 ← fq.F.Insts.CoreOpsArithAddFF.add claim f2
  let want ← fq.F.Insts.CoreOpsArithSubFF.sub f3 «public»
  ok (weights1, want)

/-- [aggregate_flat_verify_203::primes::held::matrix_side]:
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
def _root_.aggregate_flat_verify_203.primes.held.matrix_side
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (r : primes.Rounds) (run1 : T0) :
  Result fp.Fp
  := do
  let s := alloc.vec.Vec.deref r.digest.slot
  let i ← statement.held.Statement.slots st
  let slots ← sides.plain.digest_slots s i
  let s1 := alloc.vec.Vec.deref r.digit
  let s2 := alloc.vec.Vec.deref r.digest.coefficient
  let point ← primes.ring_index s1 s2
  let s3 := alloc.vec.Vec.deref slots
  let s4 := alloc.vec.Vec.deref point
  let matrices ←
    sides.plain.matrix_side runRunnerInst st s3 s4 r.ring_point run1
  let i1 ← statement.held.Statement.count st
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice fp.Fp)
      slots { start := i1 }
  primes.side_value st.pin r matrices s5

/-- [aggregate_flat_verify_203::primes::held::over_digest]:
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
def _root_.aggregate_flat_verify_203.primes.held.over_digest
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (r : primes.Rounds) (run1 : T0) :
  Result (core.result.Result (fp.Fp × fp.Fp) Refusal)
  := do
  let b ← pins.Pin.digested st.pin
  if b
  then
    let f ← primes.held.matrix_side runRunnerInst st r run1
    let f1 ← primes.digest_claim st.pin r st.ct
    run.paired (core.result.Result.Ok f) (core.result.Result.Ok f1)
  else let f ← fp.Fp.ONE
       ok (core.result.Result.Ok (f, fp.Fp.ZERO))

/-- [aggregate_flat_verify_203::primes::held::clear_sums]:
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
def _root_.aggregate_flat_verify_203.primes.held.clear_sums
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (slots : Slice fq.F) (xu : Slice fq.F) (run1 : T0) :
  Result (core.result.Result (Array fq.F 2#usize) Refusal)
  := do
  let o ←
    sides.plain.public_side runRunnerInst st.challenges st.w1 slots xu run1
  match o with
  | none => ok (core.result.Result.Err check.Check.Ball)
  | some sums => ok (core.result.Result.Ok sums)

/-- [aggregate_flat_verify_203::primes::held::over_ring]:
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
def _root_.aggregate_flat_verify_203.primes.held.over_ring
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (r : primes.Rounds) (run1 : T0) :
  Result (core.result.Result primes.held.OverRing Refusal)
  := do
  let s := alloc.vec.Vec.deref r.ring.slot
  let i ← statement.held.Statement.slots st
  let slots ← sides.plain.ring_slots s i
  let s1 := alloc.vec.Vec.deref slots
  let s2 := alloc.vec.Vec.deref r.transform
  let s3 := alloc.vec.Vec.deref r.ring.coefficient
  let p ← sides.plain.key_side runRunnerInst st s1 s2 s3 run1
  let s4 := alloc.vec.Vec.deref slots
  let s5 := alloc.vec.Vec.deref r.ring.coefficient
  let r1 ← primes.held.clear_sums runRunnerInst st s4 s5 run1
  let r2 ← run.paired (core.result.Result.Ok p) r1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ((keys1, sum), clear) := val
    let i1 ← statement.held.Statement.count st
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice fq.F)
        slots { «end» := i1 }
    let f ← primes.total s6
    ok (core.result.Result.Ok { keys := keys1, sum, clear, set := f })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      primes.held.OverRing (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_203::primes::held::sides]:
    Source: 'aggregate/flat-verify/src/primes/held.rs' -/
def _root_.aggregate_flat_verify_203.primes.held.sides
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (r : primes.Rounds) (run1 : T0) :
  Result (core.result.Result primes.held.Sides Refusal)
  := do
  let b ← primes.held.fits st r
  let r1 ← need b check.Check.PointLength
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r2 ← primes.held.over_ring runRunnerInst st r run1
    let r3 ← primes.held.over_digest runRunnerInst st r run1
    let r4 ← run.paired r2 r3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r4
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (ring, (side, digest_claim)) := val
      let (ring_weights, ring_want) ←
        primes.held.ring_want st.pin.form r.ring_claim ring
      let s := alloc.vec.Vec.deref r.digit
      let v ← fp.eq_table s
      ok (core.result.Result.Ok
        { ring_weights, digit_weights := v, ring_want, side, digest_claim })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        primes.held.Sides (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      primes.held.Sides (core.convert.FromSame Refusal) residual

end aggregate_flat_verify_203
