-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Keys
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Funs.Mldsa
import Rust.FlatVerifyRegistered.Funs.Pins
import Rust.FlatVerifyRegistered.Funs.Planes
import Rust.FlatVerifyRegistered.Funs.Primes
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.RegisteredEncode
import Rust.FlatVerifyRegistered.Funs.RegisteredIndices
import Rust.FlatVerifyRegistered.Funs.RegisteredIndicesPlain
import Rust.FlatVerifyRegistered.Funs.RegisteredOpened
import Rust.FlatVerifyRegistered.Funs.RegisteredRoundsPlain
import Rust.FlatVerifyRegistered.Funs.RegisteredStatement
import Rust.FlatVerifyRegistered.Funs.Run
import Rust.FlatVerifyRegistered.Funs.TranscriptWhole
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::rounds::by_powers]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.by_powers_loop.body
  {T : Type} (coreopsarithAddInst : core.ops.arith.Add T T T)
  (coreopsarithMulInst : core.ops.arith.Mul T T T) (step : T) (x : Slice T)
  (iter : core.ops.range.Range Std.Usize) (sum : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i := Slice.len x
    let i1 ← i - 1#usize
    let i2 ← i1 - j
    let t ← Slice.index_usize x i2
    let t1 ← coreopsarithAddInst.add sum t
    let sum1 ← coreopsarithMulInst.mul t1 step
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::rounds::by_powers]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.by_powers_loop
  {T : Type} (coreopsarithAddInst : core.ops.arith.Add T T T)
  (coreopsarithMulInst : core.ops.arith.Mul T T T)
  (iter : core.ops.range.Range Std.Usize) (step : T) (x : Slice T) (sum : T) :
  Result T
  := do
  loop
    (fun (iter1, sum1) => registered.rounds.by_powers_loop.body
      coreopsarithAddInst coreopsarithMulInst step x iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::rounds::by_powers]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.by_powers
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coreopsarithAddInst :
  core.ops.arith.Add T T T) (coreopsarithMulInst : core.ops.arith.Mul T T T)
  (zero : T) (step : T) (x : Slice T) :
  Result T
  := do
  let i := Slice.len x
  registered.rounds.by_powers_loop coreopsarithAddInst coreopsarithMulInst
    { start := 0#usize, «end» := i } step x zero

/-- [aggregate_flat_verify_registered::registered::rounds::{aggregate_flat_verify_registered::registered::rounds::Carried<T>}::from]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.Carried.from
  {T : Type} (coreopsarithSubInst : core.ops.arith.Sub T T T)
  (coremarkerCopyInst : core.marker.Copy T) (coreopsarithMulInst :
  core.ops.arith.Mul T T T) (coreopsarithAddInst : core.ops.arith.Add T T T)
  (self : registered.rounds.Carried T) (start : T) :
  Result T
  := do
  let t ← coreopsarithMulInst.mul self.factor start
  coreopsarithAddInst.add t self.rest

/-- [aggregate_flat_verify_registered::registered::rounds::digest_holds]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.digest_holds
  (places : registered.rounds.Places) (sides1 : registered.rounds.Sides)
  (folds : registered.rounds.Folds) (opened : Slice registered.Leaf)
  (rows : fp.Fp) :
  Result (core.result.Result Bool Refusal)
  := do
  let s := alloc.vec.Vec.deref places.digest
  let weights1 ← fp.eq_table s
  let s1 := alloc.vec.Vec.deref weights1
  let v ← registered.rounds.plain.digest_leaves opened s1
  let s2 := alloc.vec.Vec.deref v
  let leaves ←
    registered.rounds.by_powers fp.Fp.Insts.CoreMarkerCopy
      fp.Fp.Insts.CoreOpsArithAddFpFp fp.Fp.Insts.CoreOpsArithMulFpFp
      fp.Fp.ZERO folds.digest_step s2
  let f ← fp.Fp.Insts.CoreOpsArithAddFpFp.add places.digest_claim leaves
  let (_, f1) := sides1.records
  let claim ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let f2 ←
    registered.rounds.Carried.from fp.Fp.Insts.CoreOpsArithSubFpFp
      fp.Fp.Insts.CoreMarkerCopy fp.Fp.Insts.CoreOpsArithMulFpFp
      fp.Fp.Insts.CoreOpsArithAddFpFp folds.digest_claim claim
  let b ← fp.Fp.Insts.CoreCmpPartialEqFp.eq f2 rows
  ok (core.result.Result.Ok b)

/-- [aggregate_flat_verify_registered::registered::rounds::RING_COLUMN_BITS]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.rounds.RING_COLUMN_BITS : Result Std.Usize :=
  primes.COEFFICIENT_BITS - registered.LOG_PLACES

/-- [aggregate_flat_verify_registered::registered::rounds::column_weights]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.column_weights_loop.body
  (batch : Array fq.F 7#usize) (high : alloc.vec.Vec fq.F)
  (iter : core.ops.range.Range Std.Usize) (weights1 : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights1)
  | some c =>
    let i ← registered.rounds.RING_COLUMN_BITS
    let i1 ← c >>> i
    let (m, k) ← keys.value_of_row i1
    let f ← Array.index_usize batch m
    let i2 ← registered.rounds.RING_COLUMN_BITS
    let i3 ← 1#usize <<< i2
    let i4 ← c % i3
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) high i4
    let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
    let f3 ← fq.F.times_power_of_x f2 k
    let weights2 ← alloc.vec.Vec.push weights1 f3
    ok (cont (iter1, weights2))

/-- [aggregate_flat_verify_registered::registered::rounds::column_weights]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.column_weights_loop
  (iter : core.ops.range.Range Std.Usize) (batch : Array fq.F 7#usize)
  (high : alloc.vec.Vec fq.F) (weights1 : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, weights2) => registered.rounds.column_weights_loop.body batch
      high iter1 weights2)
    (iter, weights1)

/-- [aggregate_flat_verify_registered::registered::rounds::column_weights]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.column_weights
  (batch : Array fq.F 7#usize) (point : Slice fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  let high ← fq.eq_table point
  registered.rounds.column_weights_loop
    { start := 0#usize, «end» := registered.RING_COLUMNS } batch high
    (alloc.vec.Vec.new fq.F)

/-- [aggregate_flat_verify_registered::registered::rounds::ring_holds]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.ring_holds
  (places : registered.rounds.Places) (sides1 : registered.rounds.Sides)
  (folds : registered.rounds.Folds) (opened : Slice registered.Leaf)
  (rows : fq.F) :
  Result (core.result.Result Bool Refusal)
  := do
  let s := alloc.vec.Vec.deref places.ring
  let weights1 ← registered.rounds.column_weights places.batch s
  let s1 := alloc.vec.Vec.deref weights1
  let v ← registered.rounds.plain.ring_leaves opened s1
  let s2 := alloc.vec.Vec.deref v
  let leaves ←
    registered.rounds.by_powers fq.F.Insts.CoreMarkerCopy
      fq.F.Insts.CoreOpsArithAddFF fq.F.Insts.CoreOpsArithMulFF fq.F.ZERO
      folds.ring_step s2
  let f ← fq.F.Insts.CoreOpsArithAddFF.add places.ring_claim leaves
  let (f1, _) := sides1.records
  let claim ← fq.F.Insts.CoreOpsArithAddFF.add f f1
  let f2 ←
    registered.rounds.Carried.from fq.F.Insts.CoreOpsArithSubFF
      fq.F.Insts.CoreMarkerCopy fq.F.Insts.CoreOpsArithMulFF
      fq.F.Insts.CoreOpsArithAddFF folds.ring_claim claim
  let b ← fq.F.Insts.CoreCmpPartialEqF.eq f2 rows
  ok (core.result.Result.Ok b)

/-- [aggregate_flat_verify_registered::registered::rounds::require]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.require
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (places : registered.rounds.Places) (sides1 : registered.rounds.Sides)
  (folds : registered.rounds.Folds) (fold_rows : (fq.F × fp.Fp)) (run1 : T0) :
  Result (core.result.Result Unit Refusal)
  := do
  let opened ← registered.Opened.leaves folds.opened
  let s := alloc.vec.Vec.deref opened
  let (f, f1) := fold_rows
  let r ← registered.rounds.ring_holds places sides1 folds s f
  let s1 := alloc.vec.Vec.deref opened
  let r1 ← registered.rounds.digest_holds places sides1 folds s1 f1
  let r2 ← run.paired r r1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (keys1, matrices) := val
    let r3 ← need keys1 check.Check.FoldsOverF
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      need matrices check.Check.FoldsOverFp
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_registered::registered::rounds::shifts_at]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.shifts_at_loop.body
  (y : Slice fp.Fp) (z : Slice fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (clear : fp.Fp) (carry : fp.Fp) (square : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × fp.Fp ×
    fp.Fp) (fp.Fp × fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (clear, carry))
  | some k =>
    let f ← Slice.index_usize y k
    let f1 ← Slice.index_usize z k
    let both ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f2 ← Slice.index_usize y k
    let f3 ← Slice.index_usize z k
    let f4 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f2 f3
    let f5 ← fp.Fp.Insts.CoreOpsArithSubFpFp.sub f4 both
    let one ← fp.Fp.Insts.CoreOpsArithSubFpFp.sub f5 both
    let f6 ← fp.Fp.ONE
    let f7 ← fp.Fp.Insts.CoreOpsArithSubFpFp.sub f6 one
    let none1 ← fp.Fp.Insts.CoreOpsArithSubFpFp.sub f7 both
    let f8 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul square one
    let f9 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add none1 f8
    let f10 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul clear f9
    let f11 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul carry square
    let f12 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f11 none1
    let clear1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f10 f12
    let f13 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul clear both
    let f14 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul square both
    let f15 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add one f14
    let f16 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul carry f15
    let carry1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f13 f16
    let square1 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul square square
    ok (cont (iter1, clear1, carry1, square1))

/-- [aggregate_flat_verify_registered::registered::rounds::shifts_at]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.shifts_at_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice fp.Fp) (z : Slice fp.Fp)
  (clear : fp.Fp) (carry : fp.Fp) (square : fp.Fp) :
  Result (fp.Fp × fp.Fp)
  := do
  loop
    (fun (iter1, clear1, carry1, square1) =>
      registered.rounds.shifts_at_loop.body y z iter1 clear1 carry1 square1)
    (iter, clear, carry, square)

/-- [aggregate_flat_verify_registered::registered::rounds::shifts_at]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.shifts_at
  (y : Slice fp.Fp) (rho : fp.Fp) (z : Slice fp.Fp) : Result fp.Fp := do
  let clear ← fp.Fp.ONE
  let i := Slice.len y
  let (clear1, carry) ←
    registered.rounds.shifts_at_loop { start := 0#usize, «end» := i } y z clear
      fp.Fp.ZERO rho
  fp.Fp.Insts.CoreOpsArithSubFpFp.sub clear1 carry

/-- [aggregate_flat_verify_registered::registered::rounds::after_queries]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.after_queries_loop.body
  {T : Type} (coreopsarithMulInst : core.ops.arith.Mul T T T) (step : T)
  (iter : core.ops.range.Range Std.Usize) (power : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done power)
  | some _ =>
    let power1 ← coreopsarithMulInst.mul power step
    ok (cont (iter1, power1))

/-- [aggregate_flat_verify_registered::registered::rounds::after_queries]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.after_queries_loop
  {T : Type} (coreopsarithMulInst : core.ops.arith.Mul T T T)
  (iter : core.ops.range.Range Std.Usize) (step : T) (power : T) :
  Result T
  := do
  loop
    (fun (iter1, power1) => registered.rounds.after_queries_loop.body
      coreopsarithMulInst step iter1 power1)
    (iter, power)

/-- [aggregate_flat_verify_registered::registered::rounds::after_queries]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.rounds.after_queries
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coreopsarithMulInst :
  core.ops.arith.Mul T T T) (step : T) (queries : Std.Usize) :
  Result T
  := do
  registered.rounds.after_queries_loop coreopsarithMulInst
    { start := 0#usize, «end» := queries } step step

/-- [aggregate_flat_verify_registered::registered::rounds::slot_weights]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.slot_weights_loop.body
  (point : Slice fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (weights1 : alloc.vec.Vec fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    fp.Fp)) (alloc.vec.Vec fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights1)
  | some j =>
    let f ← registered.indices.eq_at point j
    let weights2 ← alloc.vec.Vec.push weights1 f
    ok (cont (iter1, weights2))

/-- [aggregate_flat_verify_registered::registered::rounds::slot_weights]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.slot_weights_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice fp.Fp)
  (weights1 : alloc.vec.Vec fp.Fp) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  loop
    (fun (iter1, weights2) => registered.rounds.slot_weights_loop.body point
      iter1 weights2)
    (iter, weights1)

/-- [aggregate_flat_verify_registered::registered::rounds::slot_weights]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.rounds.slot_weights
  (point : Slice fp.Fp) (first : Std.Usize) («end» : Std.Usize) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  registered.rounds.slot_weights_loop { start := first, «end» } point
    (alloc.vec.Vec.new fp.Fp)

/-- [aggregate_flat_verify_registered::registered::rounds::digest_side]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.digest_side
  (st : registered.statement.Statement) (points : primes.Rounds)
  (places : registered.rounds.Places) :
  Result (fp.Fp × fp.Fp)
  := do
  let s := alloc.vec.Vec.deref points.digest.slot
  let i := Slice.len st.indices
  let i1 ← registered.statement.Statement.slots st
  let errors ← registered.rounds.slot_weights s i i1
  let s1 := alloc.vec.Vec.deref errors
  let f ← primes.side_value st.pin.base points places.matrices s1
  let f1 ← primes.digest_claim st.pin.base points st.ct
  ok (f, f1)

/-- [aggregate_flat_verify_registered::registered::rounds::LOG_RECORD_WORDS]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.rounds.LOG_RECORD_WORDS : Std.Usize := 4#usize

/-- [aggregate_flat_verify_registered::registered::rounds::at_records]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.at_records_loop.body
  {T : Type} (coreopsarithAddInst : core.ops.arith.Add T T T)
  (coreopsarithSubInst : core.ops.arith.Sub T T T) (coreopsarithMulInst :
  core.ops.arith.Mul T T T) (one : T) (row : Slice T) (z : Slice T)
  (iter : core.ops.range.Range Std.Usize) (product : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some k =>
    let a ← Slice.index_usize row k
    let i ← registered.rounds.LOG_RECORD_WORDS + k
    let b ← Slice.index_usize z i
    let t ← coreopsarithSubInst.sub one a
    let t1 ← coreopsarithSubInst.sub one b
    let t2 ← coreopsarithMulInst.mul t t1
    let t3 ← coreopsarithMulInst.mul a b
    let t4 ← coreopsarithAddInst.add t2 t3
    let product1 ← coreopsarithMulInst.mul product t4
    ok (cont (iter1, product1))

/-- [aggregate_flat_verify_registered::registered::rounds::at_records]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.at_records_loop
  {T : Type} (coreopsarithAddInst : core.ops.arith.Add T T T)
  (coreopsarithSubInst : core.ops.arith.Sub T T T) (coreopsarithMulInst :
  core.ops.arith.Mul T T T) (iter : core.ops.range.Range Std.Usize) (one : T)
  (row : Slice T) (z : Slice T) (product : T) :
  Result T
  := do
  loop
    (fun (iter1, product1) => registered.rounds.at_records_loop.body
      coreopsarithAddInst coreopsarithSubInst coreopsarithMulInst one row z
      iter1 product1)
    (iter, product)

/-- [aggregate_flat_verify_registered::registered::rounds::at_records]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.at_records
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coreopsarithAddInst :
  core.ops.arith.Add T T T) (coreopsarithSubInst : core.ops.arith.Sub T T T)
  (coreopsarithMulInst : core.ops.arith.Mul T T T) (one : T) (row : Slice T)
  (z : Slice T) :
  Result T
  := do
  let t ← Slice.index_usize z 0#usize
  let t1 ← coreopsarithSubInst.sub one t
  let t2 ← Slice.index_usize z 1#usize
  let t3 ← coreopsarithSubInst.sub one t2
  let t4 ← coreopsarithMulInst.mul t1 t3
  let t5 ← Slice.index_usize z 2#usize
  let t6 ← coreopsarithSubInst.sub one t5
  let t7 ← coreopsarithMulInst.mul t4 t6
  let t8 ← Slice.index_usize z 3#usize
  let t9 ← coreopsarithSubInst.sub one t8
  let product ← coreopsarithMulInst.mul t7 t9
  let i := Slice.len row
  registered.rounds.at_records_loop coreopsarithAddInst coreopsarithSubInst
    coreopsarithMulInst { start := 0#usize, «end» := i } one row z product

/-- [aggregate_flat_verify_registered::registered::rounds::row_point]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.row_point
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (point : link.Point T) :
  Result (alloc.vec.Vec T)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      point.coefficient { start := 4#usize }
  let i := alloc.vec.Vec.len point.slot
  let i1 ← i - 2#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T)
      point.slot { «end» := i1 }
  joined coremarkerCopyInst s s1

/-- [aggregate_flat_verify_registered::registered::rounds::digest_sides]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.digest_sides
  (st : registered.statement.Statement) (points : primes.Rounds)
  (places : registered.rounds.Places) (folds : registered.rounds.Folds)
  (y : Slice Std.U64) :
  Result (core.result.Result (Array fp.Fp 3#usize) Refusal)
  := do
  let (matrix1, cv) ← registered.rounds.digest_side st points places
  let s := alloc.vec.Vec.deref points.digit
  let s1 := alloc.vec.Vec.deref points.digest.coefficient
  let in_ring ← primes.ring_index s s1
  let s2 := alloc.vec.Vec.deref in_ring
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice fp.Fp)
      folds.digest { «end» := registered.LOG_PLACES }
  let s4 := alloc.vec.Vec.deref places.digest
  let v ← joined fp.Fp.Insts.CoreMarkerCopy s3 s4
  let s5 := alloc.vec.Vec.deref v
  let f ← registered.rounds.shifts_at s2 points.ring_point s5
  let s6 := alloc.vec.Vec.deref points.digest.slot
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice fp.Fp)
      folds.digest { start := registered.LOG_PLACES }
  let f1 ← registered.indices.plain.digest s6 s7 st.indices
  let f2 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
  let s8 := alloc.vec.Vec.deref folds.digest
  let v1 ← registered.rounds.plain.digest_powers y s8
  let s9 := alloc.vec.Vec.deref v1
  let f3 ←
    registered.rounds.by_powers fp.Fp.Insts.CoreMarkerCopy
      fp.Fp.Insts.CoreOpsArithAddFpFp fp.Fp.Insts.CoreOpsArithMulFpFp
      fp.Fp.ZERO folds.digest_step s9
  let entries ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f2 f3
  let i := Slice.len y
  let last ←
    registered.rounds.after_queries fp.Fp.Insts.CoreMarkerCopy
      fp.Fp.Insts.CoreOpsArithMulFpFp folds.digest_step i
  let f4 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul last matrix1
  let v2 ← registered.rounds.row_point fp.Fp.Insts.CoreMarkerCopy points.digest
  let s10 := alloc.vec.Vec.deref v2
  let s11 := alloc.vec.Vec.deref folds.digest
  let f5 ← fp.Fp.ONE
  let f6 ←
    registered.rounds.at_records fp.Fp.Insts.CoreMarkerCopy
      fp.Fp.Insts.CoreOpsArithAddFpFp fp.Fp.Insts.CoreOpsArithSubFpFp
      fp.Fp.Insts.CoreOpsArithMulFpFp f5 s10 s11
  let records ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f4 f6
  let f7 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul last cv
  ok (core.result.Result.Ok (Array.make 3#usize [ entries, records, f7 ]))

/-- [aggregate_flat_verify_registered::registered::rounds::at_zero]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.at_zero_loop.body
  (point : Slice fq.F) (iter : core.ops.range.Range Std.Usize) (product : fq.F)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some k =>
    let f ← Slice.index_usize point k
    let f1 ← fq.F.ONE
    let f2 ← fq.F.Insts.CoreOpsArithSubFF.sub f1 f
    let product1 ← fq.F.Insts.CoreOpsArithMulFF.mul product f2
    ok (cont (iter1, product1))

/-- [aggregate_flat_verify_registered::registered::rounds::at_zero]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.at_zero_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice fq.F) (product : fq.F)
  :
  Result fq.F
  := do
  loop
    (fun (iter1, product1) => registered.rounds.at_zero_loop.body point iter1
      product1)
    (iter, product)

/-- [aggregate_flat_verify_registered::registered::rounds::at_zero]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.at_zero (point : Slice fq.F) : Result fq.F := do
  let product ← fq.F.ONE
  let i := Slice.len point
  registered.rounds.at_zero_loop { start := 0#usize, «end» := i } point product

/-- [aggregate_flat_verify_registered::registered::rounds::eight]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.eight
  (point : Slice fq.F) :
  Result (core.result.Result (Array fq.F 8#usize) Refusal)
  := do
  let i := Slice.len point
  let r ← need (i = primes.COEFFICIENT_BITS) check.Check.PointLength
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let f ← Slice.index_usize point 0#usize
    let f1 ← Slice.index_usize point 1#usize
    let f2 ← Slice.index_usize point 2#usize
    let f3 ← Slice.index_usize point 3#usize
    let f4 ← Slice.index_usize point 4#usize
    let f5 ← Slice.index_usize point 5#usize
    let f6 ← Slice.index_usize point 6#usize
    let f7 ← Slice.index_usize point 7#usize
    ok (core.result.Result.Ok
      (Array.make 8#usize [ f, f1, f2, f3, f4, f5, f6, f7 ]))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array fq.F 8#usize) (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_registered::registered::rounds::ring_weights]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.ring_weights
  (keys1 : Array fq.F 7#usize) (minus_sum : fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  let f ← Array.index_usize keys1 0#usize
  let f1 ← Array.index_usize keys1 1#usize
  let f2 ← Array.index_usize keys1 2#usize
  let f3 ← Array.index_usize keys1 3#usize
  let f4 ← Array.index_usize keys1 4#usize
  let f5 ← Array.index_usize keys1 5#usize
  let weights1 ←
    primes.ring_weights pins.Form.Whole
      (Array.make 7#usize [ f, f1, f2, f3, f4, f5, minus_sum ])
  let f6 ← fq.F.times_power_of_x minus_sum mldsa.K
  alloc.vec.Vec.push weights1 f6

/-- [aggregate_flat_verify_registered::registered::rounds::key_side]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.key_side
  (st : registered.statement.Statement) (points : primes.Rounds)
  (places : registered.rounds.Places) :
  Result (core.result.Result ((alloc.vec.Vec fq.F) ×
    registered.rounds.plain.Transform × fq.F) Refusal)
  := do
  let s := alloc.vec.Vec.deref points.transform
  let r ← registered.rounds.eight s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref points.ring.coefficient
    let r1 ← registered.rounds.eight s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s2 := alloc.vec.Vec.deref points.ring.slot
      let i := Slice.len st.indices
      let set ← registered.indices.below s2 i
      let transform ← registered.rounds.plain.Transform.new val val1
      let f ← registered.rounds.plain.Transform.total transform
      let f1 ← fq.F.Insts.CoreOpsArithSubFF.sub fq.F.ZERO f
      let weights1 ← registered.rounds.ring_weights places.keys f1
      let i1 ← mldsa.L + 1#usize
      let i2 ← mldsa.L + 1#usize
      let i3 ← i2 + mldsa.K
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice fq.F)
          weights1 { start := i1, «end» := i3 }
      let f2 ← primes.total s3
      let f3 ← fq.F.Insts.CoreOpsArithMulFF.mul set f2
      let s4 ← lift (Array.to_slice val1)
      let f4 ← registered.rounds.at_zero s4
      let i4 ← mldsa.L + 1#usize
      let f5 ← Array.index_usize places.keys i4
      let f6 ← fq.F.Insts.CoreOpsArithMulFF.mul f4 f5
      let f7 ← fq.F.times_power_of_x f6 mldsa.K
      let «public» ← fq.F.Insts.CoreOpsArithAddFF.add f3 f7
      let f8 ← fq.F.scale set planes.Z_OFFSET
      let s5 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice fq.F)) places.keys
          { «end» := mldsa.L }
      let f9 ← primes.total s5
      let offsets ← fq.F.Insts.CoreOpsArithMulFF.mul f8 f9
      let f10 ← fq.F.Insts.CoreOpsArithAddFF.add points.ring_claim offsets
      let f11 ← fq.F.Insts.CoreOpsArithSubFF.sub f10 «public»
      ok (core.result.Result.Ok (weights1, transform, f11))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec fq.F) × registered.rounds.plain.Transform × fq.F)
        (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec fq.F) × registered.rounds.plain.Transform × fq.F)
      (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_registered::registered::rounds::ring_sides]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.ring_sides
  (st : registered.statement.Statement) (points : primes.Rounds)
  (places : registered.rounds.Places) (folds : registered.rounds.Folds)
  (x : Slice Std.U32) :
  Result (core.result.Result ((alloc.vec.Vec fq.F) × (Array fq.F 3#usize))
    Refusal)
  := do
  let r ← registered.rounds.key_side st points places
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (weights1, transform, cv) := val
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice fq.F)
        folds.ring { «end» := registered.LOG_PLACES }
    let s1 := alloc.vec.Vec.deref places.ring
    let v ← joined fq.F.Insts.CoreMarkerCopy s s1
    let s2 := alloc.vec.Vec.deref v
    let f ← registered.rounds.plain.Transform.at transform s2
    let s3 := alloc.vec.Vec.deref points.ring.slot
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F)
        folds.ring { start := registered.LOG_PLACES }
    let f1 ← registered.indices.plain.ring s3 s4 st.indices
    let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
    let s5 := alloc.vec.Vec.deref folds.ring
    let v1 ← registered.rounds.plain.ring_powers x s5
    let s6 := alloc.vec.Vec.deref v1
    let f3 ←
      registered.rounds.by_powers fq.F.Insts.CoreMarkerCopy
        fq.F.Insts.CoreOpsArithAddFF fq.F.Insts.CoreOpsArithMulFF fq.F.ZERO
        folds.ring_step s6
    let entries ← fq.F.Insts.CoreOpsArithAddFF.add f2 f3
    let i := Slice.len x
    let last ←
      registered.rounds.after_queries fq.F.Insts.CoreMarkerCopy
        fq.F.Insts.CoreOpsArithMulFF folds.ring_step i
    let v2 ← registered.rounds.row_point fq.F.Insts.CoreMarkerCopy points.ring
    let s7 := alloc.vec.Vec.deref v2
    let s8 := alloc.vec.Vec.deref folds.ring
    let f4 ← fq.F.ONE
    let f5 ←
      registered.rounds.at_records fq.F.Insts.CoreMarkerCopy
        fq.F.Insts.CoreOpsArithAddFF fq.F.Insts.CoreOpsArithSubFF
        fq.F.Insts.CoreOpsArithMulFF f4 s7 s8
    let records ← fq.F.Insts.CoreOpsArithMulFF.mul last f5
    let f6 ← fq.F.Insts.CoreOpsArithMulFF.mul last cv
    ok (core.result.Result.Ok (weights1,
      Array.make 3#usize [ entries, records, f6 ]))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec fq.F) × (Array fq.F 3#usize)) (core.convert.FromSame
      Refusal) residual

/-- [aggregate_flat_verify_registered::registered::rounds::points_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.points_of_loop.body
  (positions : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec Std.U32) (y : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some i =>
    let i1 ← Slice.index_usize positions i
    let (a, b) ← registered.points i1
    let x1 ← alloc.vec.Vec.push x a
    let y1 ← alloc.vec.Vec.push y b
    ok (cont (iter1, x1, y1))

/-- [aggregate_flat_verify_registered::registered::rounds::points_of]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.points_of_loop
  (iter : core.ops.range.Range Std.Usize) (positions : Slice Std.U32)
  (x : alloc.vec.Vec Std.U32) (y : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, x1, y1) => registered.rounds.points_of_loop.body positions
      iter1 x1 y1)
    (iter, x, y)

/-- [aggregate_flat_verify_registered::registered::rounds::points_of]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.points_of
  (positions : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len positions
  registered.rounds.points_of_loop { start := 0#usize, «end» := i } positions
    (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U64)

/-- [aggregate_flat_verify_registered::registered::rounds::sides]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.sides
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (st : registered.statement.Statement) (points : primes.Rounds)
  (places : registered.rounds.Places) (folds : registered.rounds.Folds)
  (run1 : T0) :
  Result (core.result.Result registered.rounds.Sides Refusal)
  := do
  let s := alloc.vec.Vec.deref folds.positions
  let (x, y) ← registered.rounds.points_of s
  let s1 := alloc.vec.Vec.deref x
  let r ← registered.rounds.ring_sides st points places folds s1
  let s2 := alloc.vec.Vec.deref y
  let r1 ← registered.rounds.digest_sides st points places folds s2
  let r2 ← run.paired r r1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ((ring_weights, f), g) := val
    let s3 := alloc.vec.Vec.deref points.digit
    let v ← fp.eq_table s3
    let f1 ← Array.index_usize f 0#usize
    let f2 ← Array.index_usize g 0#usize
    let f3 ← Array.index_usize f 1#usize
    let f4 ← Array.index_usize g 1#usize
    let f5 ← Array.index_usize f 2#usize
    let f6 ← Array.index_usize g 2#usize
    ok (core.result.Result.Ok
      {
        ring_weights,
        digit_weights := v,
        weights := { entries := (f1, f2), records := (f3, f4) },
        records := (f5, f6)
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      registered.rounds.Sides (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_registered::registered::rounds::draw_positions]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.draw_positions_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (positions : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (alloc.vec.Vec Std.U32))
    (oracle.plain.keyed.Chain × (Slice Std.U64) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tr.chain, tr.rest, positions))
  | some _ =>
    let (i, tr1) ← transcript.whole.Reader.draw tr
    let i1 ← registered.position i
    let positions1 ← alloc.vec.Vec.push positions i1
    ok (cont (iter1, tr1, positions1))

/-- [aggregate_flat_verify_registered::registered::rounds::draw_positions]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.draw_positions_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (positions : alloc.vec.Vec Std.U32) :
  Result (oracle.plain.keyed.Chain × (Slice Std.U64) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, tr1, positions1) => registered.rounds.draw_positions_loop.body
      iter1 tr1 positions1)
    (iter, tr, positions)

/-- [aggregate_flat_verify_registered::registered::rounds::draw_positions]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.draw_positions
  (tr : transcript.whole.Reader) (queries : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × transcript.whole.Reader)
  := do
  let (c, s, positions) ←
    registered.rounds.draw_positions_loop
      { start := 0#usize, «end» := queries } tr (alloc.vec.Vec.new Std.U32)
  ok (positions, { chain := c, rest := s })

/-- [aggregate_flat_verify_registered::registered::rounds::{aggregate_flat_verify_registered::registered::rounds::Carried<T>}::after]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.Carried.after
  {T : Type} (coreopsarithSubInst : core.ops.arith.Sub T T T)
  (coremarkerCopyInst : core.marker.Copy T) (coreopsarithMulInst :
  core.ops.arith.Mul T T T) (coreopsarithAddInst : core.ops.arith.Add T T T)
  (self : registered.rounds.Carried T) (m : Array T 2#usize) (x : T) :
  Result (registered.rounds.Carried T)
  := do
  let t ← coreopsarithMulInst.mul self.factor x
  let t1 ←
    primes.after_round coremarkerCopyInst coreopsarithAddInst
      coreopsarithSubInst coreopsarithMulInst self.rest m x
  ok { factor := t, rest := t1 }

/-- [aggregate_flat_verify_registered::registered::rounds::both_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.both_rounds_loop.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (b : registered.rounds.Bound) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × registered.rounds.Bound) ((core.result.Result
    Unit Refusal) × transcript.whole.Reader × registered.rounds.Bound))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), tr, b))
  | some j =>
    let i ← count - 1#usize
    let k ← i - j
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
            let (x, tr5) ← transcript.whole.Reader.draw_f tr4
            let (y, tr6) ← transcript.whole.Reader.draw_fp tr5
            let c ←
              registered.rounds.Carried.after fq.F.Insts.CoreOpsArithSubFF
                fq.F.Insts.CoreMarkerCopy fq.F.Insts.CoreOpsArithMulFF
                fq.F.Insts.CoreOpsArithAddFF b.ring_claim
                (Array.make 2#usize [ val, val1 ]) x
            let c1 ←
              registered.rounds.Carried.after fp.Fp.Insts.CoreOpsArithSubFpFp
                fp.Fp.Insts.CoreMarkerCopy fp.Fp.Insts.CoreOpsArithMulFpFp
                fp.Fp.Insts.CoreOpsArithAddFpFp b.digest_claim
                (Array.make 2#usize [ val2, val3 ]) y
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                fq.F) b.ring k
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                fp.Fp) b.digest k
            let v := index_mut_back1 y
            let v1 := index_mut_back x
            ok (cont (iter1, tr6,
              { ring := v1, digest := v, ring_claim := c, digest_claim := c1 }))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Refusal) residual
            ok (done (r4, tr4, b))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Refusal) residual
          ok (done (r3, tr3, b))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Refusal) residual
        ok (done (r2, tr2, b))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, b))

/-- [aggregate_flat_verify_registered::registered::rounds::both_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.both_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (count : Std.Usize) (b : registered.rounds.Bound) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader ×
    registered.rounds.Bound)
  := do
  loop
    (fun (iter1, tr1, b1) => registered.rounds.both_rounds_loop.body count
      iter1 tr1 b1)
    (iter, tr, b)

/-- [aggregate_flat_verify_registered::registered::rounds::both_rounds]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.rounds.both_rounds
  (tr : transcript.whole.Reader) (count : Std.Usize)
  (b : registered.rounds.Bound) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader ×
    registered.rounds.Bound)
  := do
  registered.rounds.both_rounds_loop { start := 0#usize, «end» := count } tr
    count b

/-- [aggregate_flat_verify_registered::registered::rounds::{aggregate_flat_verify_registered::registered::rounds::Bound}::new]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.Bound.new
  (ring : Std.Usize) (digest : Std.Usize) :
  Result registered.rounds.Bound
  := do
  let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO ring
  let v1 ← alloc.vec.from_elem fp.Fp.Insts.CoreCloneClone fp.Fp.ZERO digest
  let f ← fq.F.ONE
  let f1 ← fp.Fp.ONE
  ok
    {
      ring := v,
      digest := v1,
      ring_claim := { factor := f, rest := fq.F.ZERO },
      digest_claim := { factor := f1, rest := fp.Fp.ZERO }
    }

/-- [aggregate_flat_verify_registered::registered::rounds::folds]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.folds
  (tr : transcript.whole.Reader) (st : registered.statement.Statement) :
  Result ((core.result.Result registered.rounds.Folds Refusal) ×
    transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.grind tr st.pin.grind_queries
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (positions, tr2) ← registered.rounds.draw_positions tr1 st.pin.queries
    let (ring_step, tr3) ← transcript.whole.Reader.draw_f tr2
    let (digest_step, tr4) ← transcript.whole.Reader.draw_fp tr3
    let s := alloc.vec.Vec.deref positions
    let (r1, tr5) ← registered.open tr4 (st.name, st.root) s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let bits ← pins.registered.RegisteredPin.log_entries st.pin
      let b ← registered.rounds.Bound.new bits bits
      let (r2, tr6, b1) ← registered.rounds.both_rounds tr5 bits b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok
          {
            opened := val,
            positions,
            ring := b1.ring,
            digest := b1.digest,
            ring_step,
            digest_step,
            ring_claim := b1.ring_claim,
            digest_claim := b1.digest_claim
          }, tr6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            registered.rounds.Folds (core.convert.FromSame Refusal) residual
        ok (r3, tr6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          registered.rounds.Folds (core.convert.FromSame Refusal) residual
      ok (r2, tr5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        registered.rounds.Folds (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::registered::rounds::KEY_VALUES]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.rounds.KEY_VALUES : Result Std.Usize := mldsa.L + 2#usize

/-- [aggregate_flat_verify_registered::registered::rounds::batched]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.batched_loop.body
  (batch : Array fq.F 7#usize) (keys1 : Array fq.F 7#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let f ← Array.index_usize batch m
    let f1 ← Array.index_usize keys1 m
    let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
    let sum1 ← fq.F.Insts.CoreOpsArithAddFF.add sum f2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::rounds::batched]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.batched_loop
  (iter : core.ops.range.Range Std.Usize) (batch : Array fq.F 7#usize)
  (keys1 : Array fq.F 7#usize) (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, sum1) => registered.rounds.batched_loop.body batch keys1 iter1
      sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::rounds::batched]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.batched
  (batch : Array fq.F 7#usize) (keys1 : Array fq.F 7#usize) : Result fq.F := do
  let i ← registered.rounds.KEY_VALUES
  registered.rounds.batched_loop { start := 0#usize, «end» := i } batch keys1
    fq.F.ZERO

/-- [aggregate_flat_verify_registered::registered::rounds::draw_batch]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.draw_batch_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (batch : Array fq.F 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (Array fq.F 7#usize)) (oracle.plain.keyed.Chain ×
    (Slice Std.U64) × (Array fq.F 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tr.chain, tr.rest, batch))
  | some m =>
    let (f, tr1) ← transcript.whole.Reader.draw_f tr
    let a ← Array.update batch m f
    ok (cont (iter1, tr1, a))

/-- [aggregate_flat_verify_registered::registered::rounds::draw_batch]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.draw_batch_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (batch : Array fq.F 7#usize) :
  Result (oracle.plain.keyed.Chain × (Slice Std.U64) × (Array fq.F 7#usize))
  := do
  loop
    (fun (iter1, tr1, batch1) => registered.rounds.draw_batch_loop.body iter1
      tr1 batch1)
    (iter, tr, batch)

/-- [aggregate_flat_verify_registered::registered::rounds::draw_batch]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.draw_batch
  (tr : transcript.whole.Reader) :
  Result ((Array fq.F 7#usize) × transcript.whole.Reader)
  := do
  let batch := Array.repeat 7#usize fq.F.ZERO
  let i ← registered.rounds.KEY_VALUES
  let (c, s, batch1) ←
    registered.rounds.draw_batch_loop { start := 0#usize, «end» := i } tr batch
  ok (batch1, { chain := c, rest := s })

/-- [aggregate_flat_verify_registered::registered::rounds::read_keys]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.read_keys_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (keys1 : Array fq.F 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (Array fq.F 7#usize)) ((core.result.Result (Array
    fq.F 7#usize) Refusal) × transcript.whole.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok keys1, tr))
  | some m =>
    let (r, tr1) ← transcript.whole.Reader.read_f tr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.update keys1 m val
      ok (cont (iter1, tr1, a))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array fq.F 7#usize) (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1))

/-- [aggregate_flat_verify_registered::registered::rounds::read_keys]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.read_keys_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (keys1 : Array fq.F 7#usize) :
  Result ((core.result.Result (Array fq.F 7#usize) Refusal) ×
    transcript.whole.Reader)
  := do
  loop
    (fun (iter1, tr1, keys2) => registered.rounds.read_keys_loop.body iter1 tr1
      keys2)
    (iter, tr, keys1)

/-- [aggregate_flat_verify_registered::registered::rounds::read_keys]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.read_keys
  (tr : transcript.whole.Reader) :
  Result ((core.result.Result (Array fq.F 7#usize) Refusal) ×
    transcript.whole.Reader)
  := do
  let keys1 := Array.repeat 7#usize fq.F.ZERO
  let i ← registered.rounds.KEY_VALUES
  registered.rounds.read_keys_loop { start := 0#usize, «end» := i } tr keys1

/-- [aggregate_flat_verify_registered::registered::rounds::digest_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.digest_rounds_loop.body
  (low : Std.Usize) (high : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (b : registered.rounds.Bound) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × registered.rounds.Bound) ((core.result.Result
    Unit Refusal) × transcript.whole.Reader × registered.rounds.Bound))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), tr, b))
  | some j =>
    let i ← high - 1#usize
    let i1 ← j - low
    let k ← i - i1
    let (r, tr1) ← transcript.whole.Reader.read_fp tr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, tr2) ← transcript.whole.Reader.read_fp tr1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (y, tr3) ← transcript.whole.Reader.draw_fp tr2
        let c ←
          registered.rounds.Carried.after fp.Fp.Insts.CoreOpsArithSubFpFp
            fp.Fp.Insts.CoreMarkerCopy fp.Fp.Insts.CoreOpsArithMulFpFp
            fp.Fp.Insts.CoreOpsArithAddFpFp b.digest_claim
            (Array.make 2#usize [ val, val1 ]) y
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.Fp)
            b.digest k
        let v := index_mut_back y
        ok (cont (iter1, tr3, { b with digest := v, digest_claim := c }))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Refusal) residual
        ok (done (r2, tr2, b))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, b))

/-- [aggregate_flat_verify_registered::registered::rounds::digest_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.digest_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (low : Std.Usize) (high : Std.Usize) (b : registered.rounds.Bound) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader ×
    registered.rounds.Bound)
  := do
  loop
    (fun (iter1, tr1, b1) => registered.rounds.digest_rounds_loop.body low high
      iter1 tr1 b1)
    (iter, tr, b)

/-- [aggregate_flat_verify_registered::registered::rounds::digest_rounds]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.rounds.digest_rounds
  (tr : transcript.whole.Reader) (low : Std.Usize) (high : Std.Usize)
  (b : registered.rounds.Bound) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader ×
    registered.rounds.Bound)
  := do
  registered.rounds.digest_rounds_loop { start := low, «end» := high } tr low
    high b

/-- [aggregate_flat_verify_registered::registered::rounds::DIGEST_COLUMN_BITS]
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.rounds.DIGEST_COLUMN_BITS : Result Std.Usize := do
  let i ← primes.DIGEST_BITS
  i - registered.LOG_PLACES

/-- [aggregate_flat_verify_registered::registered::rounds::places]:
    Source: 'aggregate/flat-verify/src/registered/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.places
  (tr : transcript.whole.Reader) :
  Result ((core.result.Result registered.rounds.Places Refusal) ×
    transcript.whole.Reader)
  := do
  let (r, tr1) ← registered.rounds.read_keys tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← transcript.whole.Reader.read_fp tr1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (batch, tr3) ← registered.rounds.draw_batch tr2
      let i ← registered.rounds.RING_COLUMN_BITS
      let i1 ← registered.rounds.DIGEST_COLUMN_BITS
      let b ← registered.rounds.Bound.new i i1
      let i2 ← registered.rounds.RING_COLUMN_BITS
      let i3 ← registered.rounds.DIGEST_COLUMN_BITS
      let (r2, tr4, b1) ← registered.rounds.digest_rounds tr3 i2 i3 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i4 ← registered.rounds.RING_COLUMN_BITS
        let (r3, tr5, b2) ← registered.rounds.both_rounds tr4 i4 b1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let f ← registered.rounds.batched batch val
          let f1 ←
            registered.rounds.Carried.from fq.F.Insts.CoreOpsArithSubFF
              fq.F.Insts.CoreMarkerCopy fq.F.Insts.CoreOpsArithMulFF
              fq.F.Insts.CoreOpsArithAddFF b2.ring_claim f
          let f2 ←
            registered.rounds.Carried.from fp.Fp.Insts.CoreOpsArithSubFpFp
              fp.Fp.Insts.CoreMarkerCopy fp.Fp.Insts.CoreOpsArithMulFpFp
              fp.Fp.Insts.CoreOpsArithAddFpFp b2.digest_claim val1
          ok (core.result.Result.Ok
            {
              keys := val,
              matrices := val1,
              batch,
              ring := b2.ring,
              digest := b2.digest,
              ring_claim := f1,
              digest_claim := f2
            }, tr5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              registered.rounds.Places (core.convert.FromSame Refusal) residual
          ok (r4, tr5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            registered.rounds.Places (core.convert.FromSame Refusal) residual
        ok (r3, tr4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          registered.rounds.Places (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        registered.rounds.Places (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

end aggregate_flat_verify_registered
