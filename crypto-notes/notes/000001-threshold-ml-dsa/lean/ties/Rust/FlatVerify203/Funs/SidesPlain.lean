-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Fp
import Rust.FlatVerify203.Funs.Fq
import Rust.FlatVerify203.Funs.Keys
import Rust.FlatVerify203.Funs.Matrix
import Rust.FlatVerify203.Funs.Mldsa
import Rust.FlatVerify203.Funs.MldsaBall
import Rust.FlatVerify203.Funs.Primes
import Rust.FlatVerify203.Funs.StatementHeld
import Rust.FlatVerify203.Funs.WeightsPlain
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::sides::plain::digest_slots]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.digest_slots
  (point : Slice fp.Fp) (_slots : Std.Usize) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  fp.eq_table point

/-- [aggregate_flat_verify_203::sides::plain::wide_total]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.wide_total_loop.body
  (x : Slice fp.Fp) (iter : core.ops.range.Range Std.Usize) (sum : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ← Slice.index_usize x i
    let sum1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add sum f
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::sides::plain::wide_total]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.wide_total_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fp.Fp) (sum : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, sum1) => sides.plain.wide_total_loop.body x iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::sides::plain::wide_total]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.wide_total (x : Slice fp.Fp) : Result fp.Fp := do
  let i := Slice.len x
  sides.plain.wide_total_loop { start := 0#usize, «end» := i } x fp.Fp.ZERO

/-- [aggregate_flat_verify_203::sides::plain::narrowed]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.narrowed_loop.body
  (sum : Array Std.U128 5#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let i ← Array.index_usize sum t
    let i1 ← fp.reduce i
    let a ← Array.update x t i1
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_203::sides::plain::narrowed]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.narrowed_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U128 5#usize)
  (x : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, x1) => sides.plain.narrowed_loop.body sum iter1 x1)
    (iter, x)

/-- [aggregate_flat_verify_203::sides::plain::narrowed]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.narrowed (sum : Array Std.U128 5#usize) : Result fp.Fp := do
  let x := Array.repeat 5#usize 0#u64
  let x1 ←
    sides.plain.narrowed_loop { start := 0#usize, «end» := fp.DEGREE } sum x
  ok x1

/-- [aggregate_flat_verify_203::sides::plain::place]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.place
  (job : Std.Usize) (x : Std.Usize) : Result Std.Usize := do
  let i ← 32#usize * job
  let i1 ← x % 32#usize
  let i2 ← i + i1
  let i3 ← x / 32#usize
  let i4 ← 512#usize * i3
  i2 + i4

/-- [aggregate_flat_verify_203::sides::plain::PLACES]
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.sides.plain.PLACES : Std.Usize := 256#usize

/-- [aggregate_flat_verify_203::sides::plain::shifted]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.shifted_loop.body
  (weights1 : Slice fp.Fp) (sums : Slice (Array Std.U128 5#usize))
  (job : Std.Usize) (iter : core.ops.range.Range Std.Usize) (all : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some x =>
    let i ← sides.plain.place job x
    let f ← Slice.index_usize weights1 i
    let a ← Slice.index_usize sums x
    let f1 ← sides.plain.narrowed a
    let f2 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let all1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add all f2
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_203::sides::plain::shifted]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.shifted_loop
  (iter : core.ops.range.Range Std.Usize) (weights1 : Slice fp.Fp)
  (sums : Slice (Array Std.U128 5#usize)) (job : Std.Usize) (all : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, all1) => sides.plain.shifted_loop.body weights1 sums job iter1
      all1)
    (iter, all)

/-- [aggregate_flat_verify_203::sides::plain::shifted]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.sides.plain.shifted
  (weights1 : Slice fp.Fp) (sums : Slice (Array Std.U128 5#usize))
  (job : Std.Usize) :
  Result fp.Fp
  := do
  sides.plain.shifted_loop { start := 0#usize, «end» := sides.plain.PLACES }
    weights1 sums job fp.Fp.ZERO

/-- [aggregate_flat_verify_203::sides::plain::add_pair]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.add_pair_loop.body
  (a : Std.U64) (b : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U128 5#usize) (w : fp.Fp) (v : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    5#usize) × fp.Fp × fp.Fp) (Array Std.U128 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← lift (UScalar.cast .U128 a)
    let i1 ← Array.index_usize w t
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i * i2
    let i4 ← lift (UScalar.cast .U128 b)
    let i5 ← Array.index_usize v t
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← i4 * i6
    let i8 ← i3 + i7
    let i9 ← Array.index_usize sum t
    let i10 ← i9 + i8
    let a1 ← Array.update sum t i10
    ok (cont (iter1, a1, w, v))

/-- [aggregate_flat_verify_203::sides::plain::add_pair]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.add_pair_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U128 5#usize)
  (a : Std.U64) (w : fp.Fp) (b : Std.U64) (v : fp.Fp) :
  Result (Array Std.U128 5#usize)
  := do
  loop
    (fun (iter1, sum1, w1, v1) => sides.plain.add_pair_loop.body a b iter1 sum1
      w1 v1)
    (iter, sum, w, v)

/-- [aggregate_flat_verify_203::sides::plain::add_pair]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.sides.plain.add_pair
  (sum : Array Std.U128 5#usize) (a : Std.U64) (w : fp.Fp) (b : Std.U64)
  (v : fp.Fp) :
  Result (Array Std.U128 5#usize)
  := do
  sides.plain.add_pair_loop { start := 0#usize, «end» := fp.DEGREE } sum a w b
    v

/-- [aggregate_flat_verify_203::sides::plain::add_matrix]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.add_matrix_loop.body
  (key : keys.Key) (job : Std.Usize) (w : fp.Fp) (v : fp.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U128 5#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    Std.U128 5#usize))) (Slice (Array Std.U128 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let t ← sides.plain.place job x
    let (a, index_mut_back) ← Slice.index_mut_usize sums x
    let i ← keys.Key.matrix_value key 0#usize t
    let i1 ← keys.Key.matrix_value key 1#usize t
    let a1 ← sides.plain.add_pair a i w i1 v
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [aggregate_flat_verify_203::sides::plain::add_matrix]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.add_matrix_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U128 5#usize)) (key : keys.Key) (job : Std.Usize)
  (w : fp.Fp) (v : fp.Fp) :
  Result (Slice (Array Std.U128 5#usize))
  := do
  loop
    (fun (iter1, sums1) => sides.plain.add_matrix_loop.body key job w v iter1
      sums1)
    (iter, sums)

/-- [aggregate_flat_verify_203::sides::plain::add_matrix]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.add_matrix
  (sums : Slice (Array Std.U128 5#usize)) (key : keys.Key) (job : Std.Usize)
  (w : fp.Fp) :
  Result (Slice (Array Std.U128 5#usize))
  := do
  let v ← fp.Fp.times_x w
  sides.plain.add_matrix_loop { start := 0#usize, «end» := sides.plain.PLACES }
    sums key job w v

/-- [aggregate_flat_verify_203::sides::plain::matrix_sums]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.matrix_sums_loop.body
  (p : pins.Pin) (h : keys.Held) (s : Slice Std.U8) (s1 : Slice Std.Usize)
  (s2 : Slice (Array Std.U8 64#usize)) (s3 : Slice (Array Std.U8 768#usize))
  (s4 : Slice (Array Std.U8 48#usize)) (s5 : Slice Std.U8) (w : Slice fp.Fp)
  (job : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U128 5#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U128 5#usize))) (alloc.vec.Vec (Array Std.U128 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let k ←
      statement.held.Statement.signer
        {
          pin := p,
          held := h,
          bitmap := s,
          indices := s1,
          mu := s2,
          w1 := s3,
          challenges := s4,
          ct := s5
        } j
    let f ← Slice.index_usize w j
    let s7 ← sides.plain.add_matrix s6 k job f
    let sums1 := deref_mut_back s7
    ok (cont (iter1, sums1))

/-- [aggregate_flat_verify_203::sides::plain::matrix_sums]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.matrix_sums_loop
  (iter : core.ops.range.Range Std.Usize) (p : pins.Pin) (h : keys.Held)
  (s : Slice Std.U8) (s1 : Slice Std.Usize)
  (s2 : Slice (Array Std.U8 64#usize)) (s3 : Slice (Array Std.U8 768#usize))
  (s4 : Slice (Array Std.U8 48#usize)) (s5 : Slice Std.U8) (w : Slice fp.Fp)
  (job : Std.Usize) (sums : alloc.vec.Vec (Array Std.U128 5#usize)) :
  Result (alloc.vec.Vec (Array Std.U128 5#usize))
  := do
  loop
    (fun (iter1, sums1) => sides.plain.matrix_sums_loop.body p h s s1 s2 s3 s4
      s5 w job iter1 sums1)
    (iter, sums)

/-- [aggregate_flat_verify_203::sides::plain::matrix_sums]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.matrix_sums
  (st : statement.held.Statement) (w : Slice fp.Fp) (job : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U128 5#usize))
  := do
  let a := Array.repeat 5#usize 0#u128
  let sums ←
    alloc.vec.from_elem (core.clone.CloneArray 5#usize core.clone.CloneU128) a
      sides.plain.PLACES
  let i ← statement.held.Statement.count st
  sides.plain.matrix_sums_loop { start := 0#usize, «end» := i } st.pin 
    st.held st.bitmap st.indices st.mu st.w1 st.challenges st.ct w job sums

/-- [aggregate_flat_verify_203::sides::plain::matrix_side]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.matrix_side_loop.body
  (p : pins.Pin) (h : keys.Held) (s : Slice Std.U8) (s1 : Slice Std.Usize)
  (s2 : Slice (Array Std.U8 64#usize)) (s3 : Slice (Array Std.U8 768#usize))
  (s4 : Slice (Array Std.U8 48#usize)) (s5 : Slice Std.U8) (w : Slice fp.Fp)
  (om : alloc.vec.Vec fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    fp.Fp)) (alloc.vec.Vec fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some job =>
    let s6 := alloc.vec.Vec.deref om
    let v ←
      sides.plain.matrix_sums
        {
          pin := p,
          held := h,
          bitmap := s,
          indices := s1,
          mu := s2,
          w1 := s3,
          challenges := s4,
          ct := s5
        } w job
    let s7 := alloc.vec.Vec.deref v
    let f ← sides.plain.shifted s6 s7 job
    let all1 ← alloc.vec.Vec.push all f
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_203::sides::plain::matrix_side]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.matrix_side_loop
  (iter : core.ops.range.Range Std.Usize) (p : pins.Pin) (h : keys.Held)
  (s : Slice Std.U8) (s1 : Slice Std.Usize)
  (s2 : Slice (Array Std.U8 64#usize)) (s3 : Slice (Array Std.U8 768#usize))
  (s4 : Slice (Array Std.U8 48#usize)) (s5 : Slice Std.U8) (w : Slice fp.Fp)
  (om : alloc.vec.Vec fp.Fp) (all : alloc.vec.Vec fp.Fp) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  loop
    (fun (iter1, all1) => sides.plain.matrix_side_loop.body p h s s1 s2 s3 s4
      s5 w om iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_203::sides::plain::matrix_side]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.matrix_side
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (w : Slice fp.Fp) (y : Slice fp.Fp) (rho : fp.Fp) (run1 : T0) :
  Result fp.Fp
  := do
  let om ← weights.plain.shift_table y rho
  let i ← matrix.DEGREE / sides.plain.PLACES
  let parts ←
    sides.plain.matrix_side_loop { start := 0#usize, «end» := i } st.pin
      st.held st.bitmap st.indices st.mu st.w1 st.challenges st.ct w om
      (alloc.vec.Vec.new fp.Fp)
  let s := alloc.vec.Vec.deref parts
  sides.plain.wide_total s

/-- [aggregate_flat_verify_203::sides::plain::ring_slots]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.ring_slots
  (point : Slice fq.F) (_slots : Std.Usize) : Result (alloc.vec.Vec fq.F) := do
  fq.eq_table point

/-- [aggregate_flat_verify_203::sides::plain::reduced]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.reduced_loop.body
  (sum : Array Std.U64 9#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let i ← Array.index_usize sum t
    let i1 ← lift (UScalar.cast .U64 fq.Q)
    let i2 ← i % i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let a ← Array.update x t i3
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_203::sides::plain::reduced]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 9#usize)
  (x : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, x1) => sides.plain.reduced_loop.body sum iter1 x1)
    (iter, x)

/-- [aggregate_flat_verify_203::sides::plain::reduced]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.reduced (sum : Array Std.U64 9#usize) : Result fq.F := do
  let x := Array.repeat 9#usize 0#u32
  let x1 ←
    sides.plain.reduced_loop { start := 0#usize, «end» := fq.DEGREE } sum x
  ok x1

/-- [aggregate_flat_verify_203::sides::plain::weighed]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.weighed_loop.body
  (weights1 : Slice fq.F) (sums : Slice (Array Std.U64 9#usize))
  (iter : core.ops.range.Range Std.Usize) (all : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let f ← Slice.index_usize weights1 i
    let a ← Slice.index_usize sums i
    let f1 ← sides.plain.reduced a
    let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
    let all1 ← fq.F.Insts.CoreOpsArithAddFF.add all f2
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_203::sides::plain::weighed]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (weights1 : Slice fq.F)
  (sums : Slice (Array Std.U64 9#usize)) (all : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, all1) => sides.plain.weighed_loop.body weights1 sums iter1
      all1)
    (iter, all)

/-- [aggregate_flat_verify_203::sides::plain::weighed]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.sides.plain.weighed
  (weights1 : Slice fq.F) (sums : Slice (Array Std.U64 9#usize)) :
  Result fq.F
  := do
  sides.plain.weighed_loop { start := 0#usize, «end» := mldsa.N } weights1 sums
    fq.F.ZERO

/-- [aggregate_flat_verify_203::sides::plain::add_scaled]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.add_scaled_loop.body
  (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 9#usize) (w : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    9#usize) × fq.F) (Array Std.U64 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← lift (UScalar.cast .U64 x)
    let i1 ← Array.index_usize w t
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i * i2
    let i4 ← Array.index_usize sum t
    let i5 ← i4 + i3
    let a ← Array.update sum t i5
    ok (cont (iter1, a, w))

/-- [aggregate_flat_verify_203::sides::plain::add_scaled]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 9#usize)
  (x : Std.U32) (w : fq.F) :
  Result (Array Std.U64 9#usize)
  := do
  loop
    (fun (iter1, sum1, w1) => sides.plain.add_scaled_loop.body x iter1 sum1 w1)
    (iter, sum, w)

/-- [aggregate_flat_verify_203::sides::plain::add_scaled]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.sides.plain.add_scaled
  (sum : Array Std.U64 9#usize) (x : Std.U32) (w : fq.F) :
  Result (Array Std.U64 9#usize)
  := do
  sides.plain.add_scaled_loop { start := 0#usize, «end» := fq.DEGREE } sum x w

/-- [aggregate_flat_verify_203::sides::plain::add_row]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.add_row_loop.body
  (key : keys.Key) (k : Std.Usize) (m : Std.Usize) (w : fq.F)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    9#usize))) (Slice (Array Std.U64 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (a, index_mut_back) ← Slice.index_mut_usize sums i
    let i1 ← keys.Key.value key k m i
    let a1 ← sides.plain.add_scaled a i1 w
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [aggregate_flat_verify_203::sides::plain::add_row]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.add_row_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 9#usize)) (key : keys.Key) (k : Std.Usize)
  (m : Std.Usize) (w : fq.F) :
  Result (Slice (Array Std.U64 9#usize))
  := do
  loop
    (fun (iter1, sums1) => sides.plain.add_row_loop.body key k m w iter1 sums1)
    (iter, sums)

/-- [aggregate_flat_verify_203::sides::plain::add_row]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.sides.plain.add_row
  (sums : Slice (Array Std.U64 9#usize)) (key : keys.Key) (k : Std.Usize)
  (m : Std.Usize) (w : fq.F) :
  Result (Slice (Array Std.U64 9#usize))
  := do
  sides.plain.add_row_loop { start := 0#usize, «end» := mldsa.N } sums key k m
    w

/-- [aggregate_flat_verify_203::sides::plain::add_column]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.add_column_loop.body
  (key : keys.Key) (m : Std.Usize) (w : fq.F)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    9#usize))) (Slice (Array Std.U64 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let f ← fq.F.times_power_of_x w k
    let sums1 ← sides.plain.add_row sums key k m f
    ok (cont (iter1, sums1))

/-- [aggregate_flat_verify_203::sides::plain::add_column]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.add_column_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 9#usize)) (key : keys.Key) (m : Std.Usize)
  (w : fq.F) :
  Result (Slice (Array Std.U64 9#usize))
  := do
  loop
    (fun (iter1, sums1) => sides.plain.add_column_loop.body key m w iter1
      sums1)
    (iter, sums)

/-- [aggregate_flat_verify_203::sides::plain::add_column]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.sides.plain.add_column
  (sums : Slice (Array Std.U64 9#usize)) (key : keys.Key) (m : Std.Usize)
  (w : fq.F) :
  Result (Slice (Array Std.U64 9#usize))
  := do
  sides.plain.add_column_loop { start := 0#usize, «end» := mldsa.K } sums key m
    w

/-- [aggregate_flat_verify_203::sides::plain::column_sums]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.column_sums_loop.body
  (p : pins.Pin) (h : keys.Held) (s : Slice Std.U8) (s1 : Slice Std.Usize)
  (s2 : Slice (Array Std.U8 64#usize)) (s3 : Slice (Array Std.U8 768#usize))
  (s4 : Slice (Array Std.U8 48#usize)) (s5 : Slice Std.U8) (w : Slice fq.F)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U64 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 9#usize))) (alloc.vec.Vec (Array Std.U64 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let k ←
      statement.held.Statement.signer
        {
          pin := p,
          held := h,
          bitmap := s,
          indices := s1,
          mu := s2,
          w1 := s3,
          challenges := s4,
          ct := s5
        } j
    let f ← Slice.index_usize w j
    let s7 ← sides.plain.add_column s6 k m f
    let sums1 := deref_mut_back s7
    ok (cont (iter1, sums1))

/-- [aggregate_flat_verify_203::sides::plain::column_sums]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.column_sums_loop
  (iter : core.ops.range.Range Std.Usize) (p : pins.Pin) (h : keys.Held)
  (s : Slice Std.U8) (s1 : Slice Std.Usize)
  (s2 : Slice (Array Std.U8 64#usize)) (s3 : Slice (Array Std.U8 768#usize))
  (s4 : Slice (Array Std.U8 48#usize)) (s5 : Slice Std.U8) (w : Slice fq.F)
  (m : Std.Usize) (sums : alloc.vec.Vec (Array Std.U64 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 9#usize))
  := do
  loop
    (fun (iter1, sums1) => sides.plain.column_sums_loop.body p h s s1 s2 s3 s4
      s5 w m iter1 sums1)
    (iter, sums)

/-- [aggregate_flat_verify_203::sides::plain::column_sums]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.column_sums
  (st : statement.held.Statement) (w : Slice fq.F) (m : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 9#usize))
  := do
  let a := Array.repeat 9#usize 0#u64
  let sums ←
    alloc.vec.from_elem (core.clone.CloneArray 9#usize core.clone.CloneU64) a
      mldsa.N
  let i ← statement.held.Statement.count st
  sides.plain.column_sums_loop { start := 0#usize, «end» := i } st.pin 
    st.held st.bitmap st.indices st.mu st.w1 st.challenges st.ct w m sums

/-- [aggregate_flat_verify_203::sides::plain::key_side]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.key_side_loop.body
  (p : pins.Pin) (h : keys.Held) (s : Slice Std.U8) (s1 : Slice Std.Usize)
  (s2 : Slice (Array Std.U8 64#usize)) (s3 : Slice (Array Std.U8 768#usize))
  (s4 : Slice (Array Std.U8 48#usize)) (s5 : Slice Std.U8) (w : Slice fq.F)
  (om : alloc.vec.Vec fq.F) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let s6 := alloc.vec.Vec.deref om
    let v ←
      sides.plain.column_sums
        {
          pin := p,
          held := h,
          bitmap := s,
          indices := s1,
          mu := s2,
          w1 := s3,
          challenges := s4,
          ct := s5
        } w m
    let s7 := alloc.vec.Vec.deref v
    let f ← sides.plain.weighed s6 s7
    let all1 ← alloc.vec.Vec.push all f
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_203::sides::plain::key_side]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.key_side_loop
  (iter : core.ops.range.Range Std.Usize) (p : pins.Pin) (h : keys.Held)
  (s : Slice Std.U8) (s1 : Slice Std.Usize)
  (s2 : Slice (Array Std.U8 64#usize)) (s3 : Slice (Array Std.U8 768#usize))
  (s4 : Slice (Array Std.U8 48#usize)) (s5 : Slice Std.U8) (w : Slice fq.F)
  (om : alloc.vec.Vec fq.F) (all : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, all1) => sides.plain.key_side_loop.body p h s s1 s2 s3 s4 s5 w
      om iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_203::sides::plain::key_side]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.key_side
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (w : Slice fq.F) (rho : Slice fq.F) (xu : Slice fq.F) (run1 : T0) :
  Result ((Array fq.F 6#usize) × fq.F)
  := do
  let om ← weights.plain.transform_table rho xu
  let i ← mldsa.L + 1#usize
  let a ←
    sides.plain.key_side_loop { start := 0#usize, «end» := i } st.pin 
      st.held st.bitmap st.indices st.mu st.w1 st.challenges st.ct w om
      (alloc.vec.Vec.new fq.F)
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) a 0#usize
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) a 1#usize
  let f2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) a 2#usize
  let f3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) a 3#usize
  let f4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) a 4#usize
  let f5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) a 5#usize
  let s := alloc.vec.Vec.deref om
  let f6 ← primes.total s
  ok (Array.make 6#usize [ f, f1, f2, f3, f4, f5 ], f6)

/-- [aggregate_flat_verify_203::sides::plain::with_weights]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.with_weights_loop.body
  (terms : Slice (Option (Array fq.F 2#usize))) (w : Slice fq.F)
  (iter : core.ops.range.Range Std.Usize) (c : fq.F) (high : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × fq.F) (Option
    (Array fq.F 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some (Array.make 2#usize [ c, high ])))
  | some j =>
    let term ← Slice.index_usize terms j
    match term with
    | none => ok (done none)
    | some x =>
      let f ← Slice.index_usize w j
      let f1 ← Array.index_usize x 0#usize
      let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
      let c1 ← fq.F.Insts.CoreOpsArithAddFF.add c f2
      let f3 ← Slice.index_usize w j
      let f4 ← Array.index_usize x 1#usize
      let f5 ← fq.F.Insts.CoreOpsArithMulFF.mul f3 f4
      let high1 ← fq.F.Insts.CoreOpsArithAddFF.add high f5
      ok (cont (iter1, c1, high1))

/-- [aggregate_flat_verify_203::sides::plain::with_weights]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.with_weights_loop
  (iter : core.ops.range.Range Std.Usize)
  (terms : Slice (Option (Array fq.F 2#usize))) (w : Slice fq.F) (c : fq.F)
  (high : fq.F) :
  Result (Option (Array fq.F 2#usize))
  := do
  loop
    (fun (iter1, c1, high1) => sides.plain.with_weights_loop.body terms w iter1
      c1 high1)
    (iter, c, high)

/-- [aggregate_flat_verify_203::sides::plain::with_weights]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.with_weights
  (terms : Slice (Option (Array fq.F 2#usize))) (w : Slice fq.F) :
  Result (Option (Array fq.F 2#usize))
  := do
  let i := Slice.len terms
  sides.plain.with_weights_loop { start := 0#usize, «end» := i } terms w
    fq.F.ZERO fq.F.ZERO

/-- [aggregate_flat_verify_203::sides::plain::poly_at]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.poly_at_loop.body
  (p : Array Std.U32 256#usize) (eq : Slice fq.F)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    9#usize)) (Array Std.U64 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some u =>
    let i ← Array.index_usize p u
    let f ← Slice.index_usize eq u
    let sum1 ← sides.plain.add_scaled sum i f
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::sides::plain::poly_at]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.poly_at_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (eq : Slice fq.F) (sum : Array Std.U64 9#usize) :
  Result (Array Std.U64 9#usize)
  := do
  loop
    (fun (iter1, sum1) => sides.plain.poly_at_loop.body p eq iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::sides::plain::poly_at]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.poly_at
  (p : Array Std.U32 256#usize) (eq : Slice fq.F) : Result fq.F := do
  let sum := Array.repeat 9#usize 0#u64
  let sum1 ←
    sides.plain.poly_at_loop { start := 0#usize, «end» := mldsa.N } p eq sum
  sides.plain.reduced sum1

/-- [aggregate_flat_verify_203::sides::plain::high_bits_at]: loop body 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.high_bits_at_loop.body
  (w1 : Array Std.U8 768#usize) (eq : Slice fq.F)
  (iter : core.ops.range.Range Std.Usize) (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let a ← primes.w1_row w1 k
    let f ← sides.plain.poly_at a eq
    let f1 ← fq.F.times_power_of_x f k
    let sum1 ← fq.F.Insts.CoreOpsArithAddFF.add sum f1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::sides::plain::high_bits_at]: loop 0:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.high_bits_at_loop
  (iter : core.ops.range.Range Std.Usize) (w1 : Array Std.U8 768#usize)
  (eq : Slice fq.F) (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, sum1) => sides.plain.high_bits_at_loop.body w1 eq iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::sides::plain::high_bits_at]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.sides.plain.high_bits_at
  (w1 : Array Std.U8 768#usize) (eq : Slice fq.F) : Result fq.F := do
  sides.plain.high_bits_at_loop { start := 0#usize, «end» := mldsa.K } w1 eq
    fq.F.ZERO

/-- [aggregate_flat_verify_203::sides::plain::shown_at]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.shown_at
  (challenge : Array Std.U8 48#usize) (w1 : Array Std.U8 768#usize)
  (eq : Slice fq.F) :
  Result (Option (Array fq.F 2#usize))
  := do
  let o ← mldsa.ball.sample_in_ball challenge
  match o with
  | none => ok none
  | some c =>
    let f ← sides.plain.poly_at c eq
    let f1 ← sides.plain.high_bits_at w1 eq
    ok (some (Array.make 2#usize [ f, f1 ]))

/-- [aggregate_flat_verify_203::sides::plain::public_side]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.sides.plain.public_side_loop.body
  (challenges : Slice (Array Std.U8 48#usize))
  (w1 : Slice (Array Std.U8 768#usize)) (eq : alloc.vec.Vec fq.F)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Option (Array fq.F 2#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Array fq.F 2#usize)))) (alloc.vec.Vec (Option (Array fq.F
    2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let a ← Slice.index_usize challenges j
    let a1 ← Slice.index_usize w1 j
    let s := alloc.vec.Vec.deref eq
    let o1 ← sides.plain.shown_at a a1 s
    let all1 ← alloc.vec.Vec.push all o1
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_203::sides::plain::public_side]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.sides.plain.public_side_loop
  (iter : core.ops.range.Range Std.Usize)
  (challenges : Slice (Array Std.U8 48#usize))
  (w1 : Slice (Array Std.U8 768#usize)) (eq : alloc.vec.Vec fq.F)
  (all : alloc.vec.Vec (Option (Array fq.F 2#usize))) :
  Result (alloc.vec.Vec (Option (Array fq.F 2#usize)))
  := do
  loop
    (fun (iter1, all1) => sides.plain.public_side_loop.body challenges w1 eq
      iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_203::sides::plain::public_side]:
    Source: 'aggregate/flat-verify/src/sides/plain.rs' -/
def _root_.aggregate_flat_verify_203.sides.plain.public_side
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (challenges : Slice (Array Std.U8 48#usize))
  (w1 : Slice (Array Std.U8 768#usize)) (w : Slice fq.F) (xu : Slice fq.F)
  (run1 : T0) :
  Result (Option (Array fq.F 2#usize))
  := do
  let eq ← fq.eq_table xu
  let i := Slice.len w1
  let terms ←
    sides.plain.public_side_loop { start := 0#usize, «end» := i } challenges w1
      eq (alloc.vec.Vec.new (Option (Array fq.F 2#usize)))
  let s := alloc.vec.Vec.deref terms
  sides.plain.with_weights s w

end aggregate_flat_verify_203
