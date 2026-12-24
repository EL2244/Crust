-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Fp
import Rust.FlatVerify203.Funs.Fq
import Rust.FlatVerify203.Funs.Lib
import Rust.FlatVerify203.Funs.Matrix
import Rust.FlatVerify203.Funs.Mldsa
import Rust.FlatVerify203.Funs.Pins
import Rust.FlatVerify203.Funs.Planes
import Rust.FlatVerify203.Funs.TranscriptWhole
import Rust.FlatVerify203.Funs.Weights
import Rust.FlatVerify203.Funs.WeightsPlain
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::primes::kept_bits]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.kept_bits (pin : pins.Pin) : Result (Array Std.U32 2#usize) := do
  let d ← pins.Pin.digits pin
  let first ← Array.index_usize d.dropped 0#usize
  let second ← Array.index_usize d.dropped 1#usize
  match pin.digest with
  | pins.Rounding.Rounded =>
    let i ← fp.BITS - first
    let i1 ← fp.BITS - second
    ok (Array.make 2#usize [ i, i1 ])
  | pins.Rounding.Unrounded => ok (Array.repeat 2#usize fp.BITS)
  | pins.Rounding.Absent => ok (Array.repeat 2#usize 0#u32)

/-- [aggregate_flat_verify_203::primes::ct_bytes]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.ct_bytes (pin : pins.Pin) : Result Std.Usize := do
  let a ← primes.kept_bits pin
  let first ← Array.index_usize a 0#usize
  let second ← Array.index_usize a 1#usize
  let d ← pins.Pin.digits pin
  let i ← pins.Digits.ciphertexts d
  let i1 ← i * matrix.DEGREE
  let i2 ← i1 / 8#usize
  let i3 ← first + second
  let i4 ← lift (UScalar.cast .Usize i3)
  i2 * i4

/-- [aggregate_flat_verify_203::primes::digest_point]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.digest_point
  (digested : Bool) (slot : alloc.vec.Vec fp.Fp)
  (coefficient : alloc.vec.Vec fp.Fp) :
  Result (link.Point fp.Fp)
  := do
  if digested
  then ok { slot, coefficient }
  else
    ok
      {
        slot := (alloc.vec.Vec.new fp.Fp),
        coefficient := (alloc.vec.Vec.new fp.Fp)
      }

/-- [aggregate_flat_verify_203::primes::after_round]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.after_round
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coreopsarithAddInst :
  core.ops.arith.Add T T T) (coreopsarithSubInst : core.ops.arith.Sub T T T)
  (coreopsarithMulInst : core.ops.arith.Mul T T T) (claim : T)
  (a : Array T 2#usize) (x : T) :
  Result T
  := do
  let m0 ← Array.index_usize a 0#usize
  let m2 ← Array.index_usize a 1#usize
  let t ← coreopsarithSubInst.sub claim m0
  let t1 ← coreopsarithSubInst.sub t m0
  let t2 ← coreopsarithSubInst.sub t1 m2
  let t3 ← coreopsarithMulInst.mul x m2
  let t4 ← coreopsarithAddInst.add t2 t3
  let t5 ← coreopsarithMulInst.mul x t4
  coreopsarithAddInst.add m0 t5

/-- [aggregate_flat_verify_203::primes::{aggregate_flat_verify_203::primes::Carried}::after]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.Carried.after
  (self : primes.Carried) (m : Array fp.Fp 2#usize) (y : fp.Fp) :
  Result primes.Carried
  := do
  let f ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul self.from_ct y
  let f1 ←
    primes.after_round fp.Fp.Insts.CoreMarkerCopy
      fp.Fp.Insts.CoreOpsArithAddFpFp fp.Fp.Insts.CoreOpsArithSubFpFp
      fp.Fp.Insts.CoreOpsArithMulFpFp self.rest m y
  ok { from_ct := f, rest := f1 }

/-- [aggregate_flat_verify_203::primes::digit_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.digit_rounds_loop.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (digest : primes.Carried)
  (ys : alloc.vec.Vec fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × primes.Carried × (alloc.vec.Vec fp.Fp))
    ((core.result.Result (primes.Carried × (alloc.vec.Vec fp.Fp)) Refusal) ×
    transcript.whole.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (digest, ys), tr))
  | some j =>
    let (r, tr1) ← transcript.whole.Reader.read_fp tr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, tr2) ← transcript.whole.Reader.read_fp tr1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (y, tr3) ← transcript.whole.Reader.draw_fp tr2
        let digest1 ←
          primes.Carried.after digest (Array.make 2#usize [ val, val1 ]) y
        let i ← count - 1#usize
        let i1 ← i - j
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.Fp)
            ys i1
        let ys1 := index_mut_back y
        ok (cont (iter1, tr3, digest1, ys1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (primes.Carried × (alloc.vec.Vec fp.Fp)) (core.convert.FromSame
            Refusal) residual
        ok (done (r2, tr2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (primes.Carried × (alloc.vec.Vec fp.Fp)) (core.convert.FromSame
          Refusal) residual
      ok (done (r1, tr1))

/-- [aggregate_flat_verify_203::primes::digit_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.digit_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (count : Std.Usize) (digest : primes.Carried) (ys : alloc.vec.Vec fp.Fp) :
  Result ((core.result.Result (primes.Carried × (alloc.vec.Vec fp.Fp)) Refusal)
    × transcript.whole.Reader)
  := do
  loop
    (fun (iter1, tr1, digest1, ys1) => primes.digit_rounds_loop.body count
      iter1 tr1 digest1 ys1)
    (iter, tr, digest, ys)

/-- [aggregate_flat_verify_203::primes::digit_rounds]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.digit_rounds
  (tr : transcript.whole.Reader) (count : Std.Usize) (digest : primes.Carried)
  :
  Result ((core.result.Result (primes.Carried × (alloc.vec.Vec fp.Fp)) Refusal)
    × transcript.whole.Reader)
  := do
  let ys ← alloc.vec.from_elem fp.Fp.Insts.CoreCloneClone fp.Fp.ZERO count
  primes.digit_rounds_loop { start := 0#usize, «end» := count } tr count digest
    ys

/-- [aggregate_flat_verify_203::primes::joined_round]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.joined_round
  (tr : transcript.whole.Reader) :
  Result ((core.result.Result primes.Round Refusal) × transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_f tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← transcript.whole.Reader.read_f tr1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tr3) ← transcript.whole.Reader.read_fp tr2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r3, tr4) ← transcript.whole.Reader.read_fp tr3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r4, tr5) ←
            transcript.whole.Reader.grind tr4 pins.level3.GRIND_ROUNDS
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (x, tr6) ← transcript.whole.Reader.draw_f tr5
            let (f, tr7) ← transcript.whole.Reader.draw_fp tr6
            ok (core.result.Result.Ok
              {
                ring := (Array.make 2#usize [ val, val1 ]),
                digest := (Array.make 2#usize [ val2, val3 ]),
                x,
                y := f
              }, tr7)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                primes.Round (core.convert.FromSame Refusal) residual
            ok (r5, tr5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              primes.Round (core.convert.FromSame Refusal) residual
          ok (r4, tr4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            primes.Round (core.convert.FromSame Refusal) residual
        ok (r3, tr3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          primes.Round (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        primes.Round (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_203::primes::ring_round]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.ring_round
  (tr : transcript.whole.Reader) :
  Result ((core.result.Result primes.Round Refusal) × transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_f tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← transcript.whole.Reader.read_f tr1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tr3) ←
        transcript.whole.Reader.grind tr2 pins.level3.GRIND_ROUNDS
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a := Array.repeat 2#usize fp.Fp.ZERO
        let (f, tr4) ← transcript.whole.Reader.draw_f tr3
        let f1 ← fp.Fp.ONE
        ok (core.result.Result.Ok
          {
            ring := (Array.make 2#usize [ val, val1 ]),
            digest := a,
            x := f,
            y := f1
          }, tr4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            primes.Round (core.convert.FromSame Refusal) residual
        ok (r3, tr3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          primes.Round (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        primes.Round (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_203::primes::round]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.round
  (tr : transcript.whole.Reader) (digested : Bool) :
  Result ((core.result.Result primes.Round Refusal) × transcript.whole.Reader)
  := do
  if digested
  then primes.joined_round tr
  else primes.ring_round tr

/-- [aggregate_flat_verify_203::primes::COEFFICIENT_BITS]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.primes.COEFFICIENT_BITS : Std.Usize := 8#usize

/-- [aggregate_flat_verify_203::primes::coefficient_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.coefficient_rounds_loop.body
  (digested : Bool) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (ring : fq.F) (digest : primes.Carried)
  (xs : alloc.vec.Vec fq.F) (ys : alloc.vec.Vec fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × fq.F × primes.Carried × (alloc.vec.Vec fq.F) ×
    (alloc.vec.Vec fp.Fp)) ((core.result.Result primes.Bound Refusal) ×
    transcript.whole.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok { ring, digest, xs, ys }, tr))
  | some j =>
    let i ← primes.COEFFICIENT_BITS - 1#usize
    let k ← i - j
    let (r, tr1) ← primes.round tr digested
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let ring1 ←
        primes.after_round fq.F.Insts.CoreMarkerCopy
          fq.F.Insts.CoreOpsArithAddFF fq.F.Insts.CoreOpsArithSubFF
          fq.F.Insts.CoreOpsArithMulFF ring val.ring val.x
      let digest1 ← primes.Carried.after digest val.digest val.y
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) xs
          k
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.Fp)
          ys k
      let ys1 := index_mut_back1 val.y
      let xs1 := index_mut_back val.x
      ok (cont (iter1, tr1, ring1, digest1, xs1, ys1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          primes.Bound (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1))

/-- [aggregate_flat_verify_203::primes::coefficient_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.coefficient_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (digested : Bool) (ring : fq.F) (digest : primes.Carried)
  (xs : alloc.vec.Vec fq.F) (ys : alloc.vec.Vec fp.Fp) :
  Result ((core.result.Result primes.Bound Refusal) × transcript.whole.Reader)
  := do
  loop
    (fun (iter1, tr1, ring1, digest1, xs1, ys1) =>
      primes.coefficient_rounds_loop.body digested iter1 tr1 ring1 digest1 xs1
      ys1)
    (iter, tr, ring, digest, xs, ys)

/-- [aggregate_flat_verify_203::primes::coefficient_rounds]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.coefficient_rounds
  (tr : transcript.whole.Reader) (digested : Bool) (ring : fq.F)
  (digest : primes.Carried) :
  Result ((core.result.Result primes.Bound Refusal) × transcript.whole.Reader)
  := do
  let xs ←
    alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO
      primes.COEFFICIENT_BITS
  let ys ←
    alloc.vec.from_elem fp.Fp.Insts.CoreCloneClone fp.Fp.ZERO
      primes.COEFFICIENT_BITS
  primes.coefficient_rounds_loop
    { start := 0#usize, «end» := primes.COEFFICIENT_BITS } tr digested ring
    digest xs ys

/-- [aggregate_flat_verify_203::primes::after_eq_round]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.after_eq_round
  (claim : fq.F) (t : fq.F) (a : Array fq.F 2#usize) (x : fq.F) :
  Result fq.F
  := do
  let m1 ← Array.index_usize a 0#usize
  let m2 ← Array.index_usize a 1#usize
  let f ← fq.F.Insts.CoreOpsArithAddFF.add m1 m2
  let f1 ← fq.F.Insts.CoreOpsArithMulFF.mul t f
  let f2 ← fq.F.Insts.CoreOpsArithSubFF.sub claim f1
  let f3 ← fq.F.Insts.CoreOpsArithMulFF.mul x m2
  let f4 ← fq.F.Insts.CoreOpsArithAddFF.add m1 f3
  let f5 ← fq.F.Insts.CoreOpsArithMulFF.mul x f4
  fq.F.Insts.CoreOpsArithAddFF.add f2 f5

/-- [aggregate_flat_verify_203::primes::slot_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.slot_rounds_loop.body
  (digested : Bool) (batch : Slice fq.F) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (ring : fq.F) (digest : primes.Carried) (xs : alloc.vec.Vec fq.F)
  (ys : alloc.vec.Vec fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × fq.F × primes.Carried × (alloc.vec.Vec fq.F) ×
    (alloc.vec.Vec fp.Fp)) ((core.result.Result primes.Bound Refusal) ×
    transcript.whole.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok { ring, digest, xs, ys }, tr))
  | some j =>
    let i ← n - 1#usize
    let k ← i - j
    let (r, tr1) ← primes.round tr digested
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ← Slice.index_usize batch k
      let ring1 ← primes.after_eq_round ring f val.ring val.x
      let digest1 ← primes.Carried.after digest val.digest val.y
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) xs
          k
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.Fp)
          ys k
      let ys1 := index_mut_back1 val.y
      let xs1 := index_mut_back val.x
      ok (cont (iter1, tr1, ring1, digest1, xs1, ys1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          primes.Bound (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1))

/-- [aggregate_flat_verify_203::primes::slot_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.slot_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (digested : Bool) (batch : Slice fq.F) (n : Std.Usize) (ring : fq.F)
  (digest : primes.Carried) (xs : alloc.vec.Vec fq.F)
  (ys : alloc.vec.Vec fp.Fp) :
  Result ((core.result.Result primes.Bound Refusal) × transcript.whole.Reader)
  := do
  loop
    (fun (iter1, tr1, ring1, digest1, xs1, ys1) => primes.slot_rounds_loop.body
      digested batch n iter1 tr1 ring1 digest1 xs1 ys1)
    (iter, tr, ring, digest, xs, ys)

/-- [aggregate_flat_verify_203::primes::slot_rounds]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.slot_rounds
  (tr : transcript.whole.Reader) (digested : Bool) (batch : Slice fq.F) :
  Result ((core.result.Result primes.Bound Refusal) × transcript.whole.Reader)
  := do
  let n := Slice.len batch
  let f ← fp.Fp.ONE
  let xs ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO n
  let ys ← alloc.vec.from_elem fp.Fp.Insts.CoreCloneClone fp.Fp.ZERO n
  primes.slot_rounds_loop { start := 0#usize, «end» := n } tr digested batch n
    fq.F.ZERO { from_ct := f, rest := fp.Fp.ZERO } xs ys

/-- [aggregate_flat_verify_203::primes::draw_fs]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.draw_fs_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (all : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (alloc.vec.Vec fq.F)) (oracle.plain.keyed.Chain ×
    (Slice Std.U64) × (alloc.vec.Vec fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tr.chain, tr.rest, all))
  | some _ =>
    let (f, tr1) ← transcript.whole.Reader.draw_f tr
    let all1 ← alloc.vec.Vec.push all f
    ok (cont (iter1, tr1, all1))

/-- [aggregate_flat_verify_203::primes::draw_fs]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.draw_fs_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (all : alloc.vec.Vec fq.F) :
  Result (oracle.plain.keyed.Chain × (Slice Std.U64) × (alloc.vec.Vec fq.F))
  := do
  loop
    (fun (iter1, tr1, all1) => primes.draw_fs_loop.body iter1 tr1 all1)
    (iter, tr, all)

/-- [aggregate_flat_verify_203::primes::draw_fs]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.draw_fs
  (tr : transcript.whole.Reader) (n : Std.Usize) :
  Result ((alloc.vec.Vec fq.F) × transcript.whole.Reader)
  := do
  let all := alloc.vec.Vec.with_capacity fq.F n
  let (c, s, all1) ←
    primes.draw_fs_loop { start := 0#usize, «end» := n } tr all
  ok (all1, { chain := c, rest := s })

/-- [aggregate_flat_verify_203::primes::first_draws]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.first_draws
  (tr : transcript.whole.Reader) (pin : pins.Pin) :
  Result ((core.result.Result ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fq.F) ×
    fp.Fp) Refusal) × transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.grind tr pin.grind_first
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (batch, tr2) ← primes.draw_fs tr1 pin.n
    let (r1, tr3) ← transcript.whole.Reader.grind_subfield tr2 pin.grind_first
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (transform, tr4) ← primes.draw_fs tr3 primes.COEFFICIENT_BITS
      let b ← pins.Pin.digested pin
      if b
      then
        let (f, tr5) ← transcript.whole.Reader.draw_fp tr4
        ok (core.result.Result.Ok (batch, transform, f), tr5)
      else ok (core.result.Result.Ok (batch, transform, fp.Fp.ZERO), tr4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fq.F) × fp.Fp)
          (core.convert.FromSame Refusal) residual
      ok (r2, tr3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fq.F) × fp.Fp)
        (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_203::primes::rounds]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.rounds
  (tr : transcript.whole.Reader) (pin : pins.Pin) :
  Result ((core.result.Result primes.Rounds Refusal) × transcript.whole.Reader)
  := do
  let digested ← pins.Pin.digested pin
  let digit_bits ←
    if digested
    then do
         let d ← pins.Pin.digits pin
         pins.Digits.log_count d
    else ok 0#usize
  let (r, tr1) ← primes.first_draws tr pin
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (batch, transform, ring_point) := val
    let s := alloc.vec.Vec.deref batch
    let (r1, tr2) ← primes.slot_rounds tr1 digested s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tr3) ←
        primes.coefficient_rounds tr2 digested val1.ring val1.digest
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r3, tr4) ← primes.digit_rounds tr3 digit_bits val2.digest
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (digest, digit) := val3
          let p ← primes.digest_point digested val1.ys val2.ys
          ok (core.result.Result.Ok
            {
              ring := { slot := val1.xs, coefficient := val2.xs },
              digest := p,
              digit,
              transform,
              ring_point,
              ring_claim := val2.ring,
              digest_from_ct := digest.from_ct,
              digest_rest := digest.rest
            }, tr4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              primes.Rounds (core.convert.FromSame Refusal) residual
          ok (r4, tr4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            primes.Rounds (core.convert.FromSame Refusal) residual
        ok (r3, tr3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          primes.Rounds (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        primes.Rounds (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_203::primes::total]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.total_loop.body
  (x : Slice fq.F) (iter : core.ops.range.Range Std.Usize) (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ← Slice.index_usize x i
    let sum1 ← fq.F.Insts.CoreOpsArithAddFF.add sum f
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::primes::total]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.total_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fq.F) (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, sum1) => primes.total_loop.body x iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::primes::total]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.total (x : Slice fq.F) : Result fq.F := do
  let i := Slice.len x
  primes.total_loop { start := 0#usize, «end» := i } x fq.F.ZERO

/-- [aggregate_flat_verify_203::primes::push_rows]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.push_rows_loop.body
  (w : fq.F) (iter : core.ops.range.Range Std.Usize)
  (weights1 : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights1)
  | some k =>
    let f ← fq.F.times_power_of_x w k
    let weights2 ← alloc.vec.Vec.push weights1 f
    ok (cont (iter1, weights2))

/-- [aggregate_flat_verify_203::primes::push_rows]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.push_rows_loop
  (iter : core.ops.range.Range Std.Usize) (weights1 : alloc.vec.Vec fq.F)
  (w : fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, weights2) => primes.push_rows_loop.body w iter1 weights2)
    (iter, weights1)

/-- [aggregate_flat_verify_203::primes::push_rows]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.primes.push_rows
  (weights1 : alloc.vec.Vec fq.F) (w : fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  primes.push_rows_loop { start := 0#usize, «end» := mldsa.K } weights1 w

/-- [aggregate_flat_verify_203::primes::INVERSE_32]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.primes.INVERSE_32 : Result Std.U32 := do
  let i ← fq.Q - 1#u32
  let i1 ← i / 32#u32
  fq.Q - i1

/-- [aggregate_flat_verify_203::primes::ring_weights]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.ring_weights
  (form : pins.Form) (values : Array fq.F 7#usize) :
  Result (alloc.vec.Vec fq.F)
  := do
  let (keys1, w) ←
    match form with
    | pins.Form.Whole =>
      do
      let i ← mldsa.L + 1#usize
      let i1 ← mldsa.L + 1#usize
      let f ← Array.index_usize values i1
      let i2 ← primes.INVERSE_32
      let f1 ← fq.F.scale f i2
      ok (i, f1)
    | pins.Form.Half =>
      do
      let i ← mldsa.L + 1#usize
      let f ← Array.index_usize values i
      ok (mldsa.L, f)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice fq.F)) values
      { «end» := keys1 }
  let weights1 ← alloc.slice.Slice.to_vec fq.F.Insts.CoreCloneClone s
  primes.push_rows weights1 w

/-- [aggregate_flat_verify_203::primes::W1_STEP]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.primes.W1_STEP : Result Std.U32 := do let i ← fq.Q - 1#u32
                                                                           i / 16#u32

/-- [aggregate_flat_verify_203::primes::in_place]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.in_place_loop.body
  (iter : core.ops.range.Range Std.Usize) (placed : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done placed)
  | some _ => let placed1 ← fp.Fp.times_x placed
              ok (cont (iter1, placed1))

/-- [aggregate_flat_verify_203::primes::in_place]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.in_place_loop
  (iter : core.ops.range.Range Std.Usize) (placed : fp.Fp) : Result fp.Fp := do
  loop
    (fun (iter1, placed1) => primes.in_place_loop.body iter1 placed1)
    (iter, placed)

/-- [aggregate_flat_verify_203::primes::in_place]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.in_place
  (x : fp.Fp) (ciphertext : Std.Usize) (half : Std.Usize) : Result fp.Fp := do
  let i ← 2#usize * ciphertext
  let i1 ← i + half
  primes.in_place_loop { start := 0#usize, «end» := i1 } x

/-- [aggregate_flat_verify_203::primes::ct_claim]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.ct_claim_loop.body
  (ct : Slice Std.U8) (point : fp.Fp) (kept : Array Std.Usize 2#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ← weights.plain.fields_at ct kept i point
    let f1 ← primes.in_place f i 0#usize
    let sum1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add sum f1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::primes::ct_claim]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.ct_claim_loop
  (iter : core.ops.range.Range Std.Usize) (ct : Slice Std.U8) (point : fp.Fp)
  (kept : Array Std.Usize 2#usize) (sum : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, sum1) => primes.ct_claim_loop.body ct point kept iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::primes::ct_claim]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.ct_claim
  (pin : pins.Pin) (ct : Slice Std.U8) (point : fp.Fp) : Result fp.Fp := do
  let a ← primes.kept_bits pin
  let first ← Array.index_usize a 0#usize
  let second ← Array.index_usize a 1#usize
  let i ← lift (UScalar.cast .Usize first)
  let i1 ← lift (UScalar.cast .Usize second)
  let d ← pins.Pin.digits pin
  let i2 ← pins.Digits.ciphertexts d
  primes.ct_claim_loop { start := 0#usize, «end» := i2 } ct point
    (Array.make 2#usize [ i, i1 ]) fp.Fp.ZERO

/-- [aggregate_flat_verify_203::primes::digest_claim]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.digest_claim
  (pin : pins.Pin) (r : primes.Rounds) (ct : Slice Std.U8) : Result fp.Fp := do
  let f ← primes.ct_claim pin ct r.ring_point
  let f1 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul r.digest_from_ct f
  fp.Fp.Insts.CoreOpsArithAddFpFp.add f1 r.digest_rest

/-- [aggregate_flat_verify_203::primes::over_ciphertexts]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.over_ciphertexts_loop.body
  (digit : Slice fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (shared : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shared)
  | some b =>
    let f ← Slice.index_usize digit b
    let f1 ← primes.in_place shared 1#usize 0#usize
    let f2 ← fp.Fp.Insts.CoreOpsArithSubFpFp.sub f1 shared
    let f3 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f f2
    let shared1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add shared f3
    ok (cont (iter1, shared1))

/-- [aggregate_flat_verify_203::primes::over_ciphertexts]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.over_ciphertexts_loop
  (iter : core.ops.range.Range Std.Usize) (digit : Slice fp.Fp)
  (shared : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, shared1) => primes.over_ciphertexts_loop.body digit iter1
      shared1)
    (iter, shared)

/-- [aggregate_flat_verify_203::primes::over_ciphertexts]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.over_ciphertexts
  (x : fp.Fp) (digit : Slice fp.Fp) : Result fp.Fp := do
  let i := Slice.len digit
  primes.over_ciphertexts_loop { start := primes.DIGIT_BITS, «end» := i } digit
    x

/-- [aggregate_flat_verify_203::primes::error_digit]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.error_digit
  (d : pins.Digits) (f : Std.Usize) : Result primes.ErrorDigit := do
  let group ← f / planes.DIGITS
  let in_slot ← pins.Digits.in_error_slot d
  let i ← group % d.errors.len
  let part ← Array.index_usize d.errors.items i
  let i1 ← f / in_slot
  let i2 ← f % in_slot
  let i3 ← group / d.errors.len
  let (i4, i5) := part
  let i6 ← f % planes.DIGITS
  ok
    {
      slot := i1,
      digit := i2,
      ciphertext := i3,
      half := i4,
      residue := i6,
      weight := i5
    }

/-- [aggregate_flat_verify_203::primes::error_count]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.error_count (pin : pins.Pin) : Result Std.Usize := do
  match pin.digest with
  | pins.Rounding.Rounded =>
    let d ← pins.Pin.digits pin
    pins.Digits.error_count d
  | pins.Rounding.Unrounded => ok 0#usize
  | pins.Rounding.Absent => ok 0#usize

/-- [aggregate_flat_verify_203::primes::error_sum]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.error_sum_loop.body
  (slots : Slice fp.Fp) (digits : Slice fp.Fp) (powers : Array fp.Fp 17#usize)
  (d : pins.Digits) (iter : core.ops.range.Range Std.Usize) (sum : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some f =>
    let «at» ← primes.error_digit d f
    let f1 ← Slice.index_usize slots «at».slot
    let f2 ← Slice.index_usize digits «at».digit
    let f3 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← Array.index_usize powers «at».residue
    let f5 ← fp.Fp.scale f4 «at».weight
    let x ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f5
    let f6 ← primes.in_place x «at».ciphertext «at».half
    let sum1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add sum f6
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::primes::error_sum]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.error_sum_loop
  (iter : core.ops.range.Range Std.Usize) (slots : Slice fp.Fp)
  (digits : Slice fp.Fp) (powers : Array fp.Fp 17#usize) (d : pins.Digits)
  (sum : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, sum1) => primes.error_sum_loop.body slots digits powers d
      iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::primes::error_sum]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.error_sum
  (pin : pins.Pin) (slots : Slice fp.Fp) (digits : Slice fp.Fp)
  (powers : Array fp.Fp 17#usize) :
  Result fp.Fp
  := do
  let d ← pins.Pin.digits pin
  let i ← primes.error_count pin
  primes.error_sum_loop { start := 0#usize, «end» := i } slots digits powers d
    fp.Fp.ZERO

/-- [aggregate_flat_verify_203::primes::powers_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.powers_of_loop.body
  (x : fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (powers : Array fp.Fp 17#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fp.Fp
    17#usize)) (Array fp.Fp 17#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done powers)
  | some g =>
    let f ← Array.index_usize powers g
    let f1 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f x
    let i ← g + 1#usize
    let a ← Array.update powers i f1
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_203::primes::powers_of]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.powers_of_loop
  (iter : core.ops.range.Range Std.Usize) (x : fp.Fp)
  (powers : Array fp.Fp 17#usize) :
  Result (Array fp.Fp 17#usize)
  := do
  loop
    (fun (iter1, powers1) => primes.powers_of_loop.body x iter1 powers1)
    (iter, powers)

/-- [aggregate_flat_verify_203::primes::powers_of]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.powers_of (x : fp.Fp) : Result (Array fp.Fp 17#usize) := do
  let f ← fp.Fp.ONE
  let powers := Array.repeat 17#usize f
  primes.powers_of_loop { start := 0#usize, «end» := planes.DIGITS } x powers

/-- [aggregate_flat_verify_203::primes::error_terms]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.error_terms
  (pin : pins.Pin) (r : primes.Rounds) (slots : Slice fp.Fp) :
  Result fp.Fp
  := do
  let powers ← primes.powers_of r.ring_point
  let s := alloc.vec.Vec.deref r.digest.coefficient
  let f ← Array.index_usize powers planes.DIGITS
  let high ← weights.power_sum s f
  let s1 := alloc.vec.Vec.deref r.digit
  let v ← fp.eq_table s1
  let s2 := alloc.vec.Vec.deref v
  let f1 ← primes.error_sum pin slots s2 powers
  fp.Fp.Insts.CoreOpsArithMulFpFp.mul high f1

/-- [aggregate_flat_verify_203::primes::side_value]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.side_value
  (pin : pins.Pin) (r : primes.Rounds) (matrices : fp.Fp) (slots : Slice fp.Fp)
  :
  Result fp.Fp
  := do
  let s := alloc.vec.Vec.deref r.digit
  let f ← primes.over_ciphertexts matrices s
  let f1 ← primes.error_terms pin r slots
  fp.Fp.Insts.CoreOpsArithSubFpFp.sub f f1

/-- [aggregate_flat_verify_203::primes::ring_index]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.ring_index
  (digit : Slice fp.Fp) (coefficient : Slice fp.Fp) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      fp.Fp) digit { «end» := primes.DIGIT_BITS }
  joined fp.Fp.Insts.CoreMarkerCopy s coefficient

/-- [aggregate_flat_verify_203::primes::w1_row]: loop body 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.primes.w1_row_loop.body
  (bytes : Array Std.U8 768#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some u =>
    let i ← mldsa.N * k
    let i1 ← i + u
    let i2 ← i1 / 2#usize
    let i3 ← Array.index_usize bytes i2
    let i4 ← u % 2#usize
    let i5 ← 4#usize * i4
    let i6 ← i3 >>> i5
    let i7 ← lift (i6 &&& 15#u8)
    let i8 ← lift (UScalar.cast .U32 i7)
    let a ← Array.update row u i8
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_203::primes::w1_row]: loop 0:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.primes.w1_row_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 768#usize)
  (k : Std.Usize) (row : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, row1) => primes.w1_row_loop.body bytes k iter1 row1)
    (iter, row)

/-- [aggregate_flat_verify_203::primes::w1_row]:
    Source: 'aggregate/flat-verify/src/primes.rs' -/
def _root_.aggregate_flat_verify_203.primes.w1_row
  (bytes : Array Std.U8 768#usize) (k : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let row := Array.repeat 256#usize 0#u32
  primes.w1_row_loop { start := 0#usize, «end» := mldsa.N } bytes k row

/-- [aggregate_flat_verify_203::primes::DIGEST_BITS]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.primes.DIGEST_BITS : Result Std.Usize :=
  primes.COEFFICIENT_BITS + primes.DIGIT_BITS

end aggregate_flat_verify_203
