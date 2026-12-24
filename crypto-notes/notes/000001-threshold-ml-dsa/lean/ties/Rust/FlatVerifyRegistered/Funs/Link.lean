-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Funs.LinkPlain
import Rust.FlatVerifyRegistered.Funs.LinkTree
import Rust.FlatVerifyRegistered.Funs.Planes
import Rust.FlatVerifyRegistered.Funs.TranscriptWhole
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::link::LOG_BLOCKS]
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.link.LOG_BLOCKS : Result Std.Usize := planes.LOG_WORDS - 4#usize

/-- [aggregate_flat_verify_registered::link::{aggregate_flat_verify_registered::link::Shape}::low]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.Shape.low (self : link.Shape) : Result Std.Usize := do
  self.r - 4#usize

/-- [aggregate_flat_verify_registered::link::{aggregate_flat_verify_registered::link::Shape}::high]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.Shape.high (self : link.Shape) : Result Std.Usize := do
  let i ← link.Shape.low self
  self.n - i

/-- [aggregate_flat_verify_registered::link::{aggregate_flat_verify_registered::link::Shape}::groups]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.Shape.groups (self : link.Shape) : Result Std.Usize := do
  let i ← link.Shape.low self
  let i1 ← 1#usize <<< i
  core.num.Usize.div_ceil self.slots i1

/-- [aggregate_flat_verify_registered::link::{aggregate_flat_verify_registered::link::Point<T>}::entry]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.Point.entry
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (self : link.Point T)
  (shape : link.Shape) :
  Result (alloc.vec.Vec T)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T)
      self.coefficient { «end» := 4#usize }
  let i ← link.Shape.low shape
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      self.slot { start := i }
  joined coremarkerCopyInst s s1

/-- [aggregate_flat_verify_registered::link::{aggregate_flat_verify_registered::link::BitClaim}::new]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.BitClaim.new
  (shape : link.Shape) (row : Slice e.E) (word : Slice e.E)
  (bit : alloc.vec.Vec e.E) (value : e.E) :
  Result link.BitClaim
  := do
  let high ← link.Shape.high shape
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) row
      { start := 4#usize }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) word { «end» := high }
  let v ← joined e.E.Insts.CoreMarkerCopy s s1
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) row { «end» := 4#usize }
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) word
      { start := high }
  let v1 ← joined e.E.Insts.CoreMarkerCopy s2 s3
  ok { slot := v, word := v1, bit, value }

/-- [aggregate_flat_verify_registered::link::ring_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.ring_of_loop.body
  (row : Array Std.U64 14#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let i ← Array.index_usize row t
    let i1 ← lift (core.convert.num.FromU64U32.from fq.Q)
    let i2 ← i % i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let a ← Array.update x t i3
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::link::ring_of]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.ring_of_loop
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U64 14#usize)
  (x : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, x1) => link.ring_of_loop.body row iter1 x1)
    (iter, x)

/-- [aggregate_flat_verify_registered::link::ring_of]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.ring_of (row : Array Std.U64 14#usize) : Result fq.F := do
  let x := Array.repeat 9#usize 0#u32
  let x1 ← link.ring_of_loop { start := 0#usize, «end» := fq.DEGREE } row x
  ok x1

/-- [aggregate_flat_verify_registered::link::digest_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.digest_of_loop.body
  (row : Array Std.U64 14#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let i ← fq.DEGREE + t
    let i1 ← Array.index_usize row i
    let i2 ← fp.P
    let i3 ← i1 % i2
    let a ← Array.update x t i3
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::link::digest_of]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.digest_of_loop
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U64 14#usize)
  (x : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, x1) => link.digest_of_loop.body row iter1 x1)
    (iter, x)

/-- [aggregate_flat_verify_registered::link::digest_of]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.digest_of (row : Array Std.U64 14#usize) : Result fp.Fp := do
  let x := Array.repeat 5#usize 0#u64
  let x1 ← link.digest_of_loop { start := 0#usize, «end» := fp.DEGREE } row x
  ok x1

/-- [aggregate_flat_verify_registered::link::ring_rows]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.ring_rows_loop.body
  (rows : Slice (Array Std.U64 14#usize)) (weights1 : alloc.vec.Vec fq.F)
  (iter : core.ops.range.Range Std.Usize) (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some y =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) weights1
        y
    let a ← Slice.index_usize rows y
    let f1 ← link.ring_of a
    let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
    let sum1 ← fq.F.Insts.CoreOpsArithAddFF.add sum f2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::link::ring_rows]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.ring_rows_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array Std.U64 14#usize)) (weights1 : alloc.vec.Vec fq.F)
  (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, sum1) => link.ring_rows_loop.body rows weights1 iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::link::ring_rows]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.ring_rows
  (rows : Slice (Array Std.U64 14#usize)) (point : Slice fq.F) :
  Result fq.F
  := do
  let weights1 ← fq.eq_table point
  let i := Slice.len rows
  link.ring_rows_loop { start := 0#usize, «end» := i } rows weights1 fq.F.ZERO

/-- [aggregate_flat_verify_registered::link::digest_rows]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.digest_rows_loop.body
  (rows : Slice (Array Std.U64 14#usize)) (weights1 : alloc.vec.Vec fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some y =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.Fp)
        weights1 y
    let a ← Slice.index_usize rows y
    let f1 ← link.digest_of a
    let f2 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let sum1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add sum f2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::link::digest_rows]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.digest_rows_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array Std.U64 14#usize)) (weights1 : alloc.vec.Vec fp.Fp)
  (sum : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, sum1) => link.digest_rows_loop.body rows weights1 iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::link::digest_rows]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.digest_rows
  (rows : Slice (Array Std.U64 14#usize)) (point : Slice fp.Fp) :
  Result fp.Fp
  := do
  let weights1 ← fp.eq_table point
  let i := Slice.len rows
  link.digest_rows_loop { start := 0#usize, «end» := i } rows weights1
    fp.Fp.ZERO

/-- [aggregate_flat_verify_registered::link::row_at]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.row_at_loop.body
  (words1 : Slice Std.U64) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U64 14#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    14#usize)) (Array Std.U64 14#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some t =>
    let i ← «at» + t
    let i1 ← Slice.index_usize words1 i
    let a ← Array.update row t i1
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::link::row_at]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.row_at_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  («at» : Std.Usize) (row : Array Std.U64 14#usize) :
  Result (Array Std.U64 14#usize)
  := do
  loop
    (fun (iter1, row1) => link.row_at_loop.body words1 «at» iter1 row1)
    (iter, row)

/-- [aggregate_flat_verify_registered::link::row_at]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.row_at
  (words1 : Slice Std.U64) («at» : Std.Usize) (width : Std.Usize) :
  Result (Array Std.U64 14#usize)
  := do
  let row := Array.repeat 14#usize 0#u64
  link.row_at_loop { start := 0#usize, «end» := width } words1 «at» row

/-- [aggregate_flat_verify_registered::link::rows_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.rows_of_loop.body
  (words1 : Slice Std.U64) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 14#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 14#usize))) (alloc.vec.Vec (Array Std.U64 14#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some y =>
    let i ← width * y
    let a ← link.row_at words1 i width
    let rows1 ← alloc.vec.Vec.push rows a
    ok (cont (iter1, rows1))

/-- [aggregate_flat_verify_registered::link::rows_of]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.rows_of_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  (width : Std.Usize) (rows : alloc.vec.Vec (Array Std.U64 14#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 14#usize))
  := do
  loop
    (fun (iter1, rows1) => link.rows_of_loop.body words1 width iter1 rows1)
    (iter, rows)

/-- [aggregate_flat_verify_registered::link::rows_of]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.rows_of
  (words1 : Slice Std.U64) (count : Std.Usize) (width : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 14#usize))
  := do
  let rows := alloc.vec.Vec.with_capacity (Array Std.U64 14#usize) count
  link.rows_of_loop { start := 0#usize, «end» := count } words1 width rows

/-- [aggregate_flat_verify_registered::link::read_short_rows]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.read_short_rows
  (tr : transcript.whole.Reader) (r : Std.Usize) (width : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 14#usize)) Refusal)
    × transcript.whole.Reader)
  := do
  let i ← width <<< r
  let (r1, tr1) ← transcript.whole.Reader.words tr i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← 1#usize <<< r
    let v ← link.rows_of val i1 width
    ok (core.result.Result.Ok v, tr1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Array Std.U64 14#usize)) (core.convert.FromSame
        Refusal) residual
    ok (r2, tr1)

/-- [aggregate_flat_verify_registered::link::read_rows]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.read_rows
  (tr : transcript.whole.Reader) (r : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 14#usize)) Refusal)
    × transcript.whole.Reader)
  := do
  let i ← link.ROW_WORDS
  link.read_short_rows tr r i

/-- [aggregate_flat_verify_registered::link::factors]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.factors_loop.body
  (first : Slice e.E) (second : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (factors : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some k =>
    let e1 ← Slice.index_usize first k
    let e2 ← Slice.index_usize second k
    let e3 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    let e4 ← e.E.plus_one e3
    let factors1 ← alloc.vec.Vec.push factors e4
    ok (cont (iter1, factors1))

/-- [aggregate_flat_verify_registered::link::factors]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.factors_loop
  (iter : core.ops.range.Range Std.Usize) (first : Slice e.E)
  (second : Slice e.E) (factors : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, factors1) => link.factors_loop.body first second iter1
      factors1)
    (iter, factors)

/-- [aggregate_flat_verify_registered::link::factors]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.factors
  (first : Slice e.E) (second : Slice e.E) : Result (alloc.vec.Vec e.E) := do
  let i := Slice.len first
  let factors := alloc.vec.Vec.with_capacity e.E i
  let i1 := Slice.len first
  link.factors_loop { start := 0#usize, «end» := i1 } first second factors

/-- [aggregate_flat_verify_registered::link::merged]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.merged_loop.body
  (first : Slice e.E) (second : Slice e.E) (inverses : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (point : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some k =>
    let e1 ← Slice.index_usize inverses k
    let e2 ← Slice.index_usize first k
    let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let e4 ← Slice.index_usize second k
    let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e3 e4
    let point1 ← alloc.vec.Vec.push point e5
    ok (cont (iter1, point1))

/-- [aggregate_flat_verify_registered::link::merged]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.merged_loop
  (iter : core.ops.range.Range Std.Usize) (first : Slice e.E)
  (second : Slice e.E) (inverses : Slice e.E) (point : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, point1) => link.merged_loop.body first second inverses iter1
      point1)
    (iter, point)

/-- [aggregate_flat_verify_registered::link::merged]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.merged
  (first : Slice e.E) (second : Slice e.E) (inverses : Slice e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  let i := Slice.len inverses
  let point := alloc.vec.Vec.with_capacity e.E i
  let i1 := Slice.len inverses
  link.merged_loop { start := 0#usize, «end» := i1 } first second inverses
    point

/-- [aggregate_flat_verify_registered::link::merge]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.merge
  (first : Slice e.E) (second : Slice e.E) (value : e.E) :
  Result (core.result.Result ((alloc.vec.Vec e.E) × e.E) Refusal)
  := do
  let v ← link.factors first second
  let s := alloc.vec.Vec.deref v
  let o ← e.inverses s
  match o with
  | none => ok (core.result.Result.Err check.Check.Pole)
  | some inverses =>
    let s1 := alloc.vec.Vec.deref inverses
    let v1 ← link.merged first second s1
    let s2 := alloc.vec.Vec.deref inverses
    let e1 ← link.tree.product s2
    let e2 ← e.E.Insts.CoreOpsArithMulEE.mul value e1
    ok (core.result.Result.Ok (v1, e2))

/-- [aggregate_flat_verify_registered::link::leaf_rounds]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.leaf_rounds
  (tr : transcript.whole.Reader) (c : link.tree.Leaves) :
  Result ((core.result.Result ((alloc.vec.Vec e.E) × e.E) Refusal) ×
    transcript.whole.Reader)
  := do
  let s := alloc.vec.Vec.deref c.first
  let s1 := alloc.vec.Vec.deref c.second
  let r ← link.merge s s1 c.value
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (point, claim) := val
    let (map, tr1) ← transcript.whole.Reader.draw_map tr
    let claim1 ← transcript.whole.Map.of map claim
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut point)
    let (r1, tr2, s3, claim2) ← link.tree.eq_rounds 4#usize tr1 s2 claim1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, tr3) ← transcript.whole.Reader.read_whole 4#usize tr2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let e1 ← Array.index_usize c.weight 0#usize
        let e2 ← Array.index_usize val1 0#usize
        let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
        let e4 ← e.E.plus_one e3
        let e5 ← Array.index_usize c.weight 1#usize
        let e6 ← Array.index_usize val1 1#usize
        let e7 ← e.E.Insts.CoreOpsArithMulEE.mul e5 e6
        let e8 ← e.E.plus_one e7
        let low ← e.E.Insts.CoreOpsArithMulEE.mul e4 e8
        let e9 ← Array.index_usize c.weight 2#usize
        let e10 ← Array.index_usize val1 2#usize
        let e11 ← e.E.Insts.CoreOpsArithMulEE.mul e9 e10
        let e12 ← e.E.plus_one e11
        let e13 ← Array.index_usize c.weight 3#usize
        let e14 ← Array.index_usize val1 3#usize
        let e15 ← e.E.Insts.CoreOpsArithMulEE.mul e13 e14
        let e16 ← e.E.plus_one e15
        let high ← e.E.Insts.CoreOpsArithMulEE.mul e12 e16
        let e17 ← e.E.Insts.CoreOpsArithMulEE.mul low high
        let e18 ← transcript.whole.Map.of map e17
        let b ← e.E.Insts.CoreCmpPartialEqE.eq e18 claim2
        let r3 ← need b check.Check.FourLeaves
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (join, tr4) ← transcript.whole.Reader.draw_es tr3 2#usize
          let s4 ← lift (Array.to_slice val1)
          let s5 := alloc.vec.Vec.deref join
          let claim3 ← e.plain.mle s4 s5
          let s6 := alloc.vec.Vec.deref join
          let point1 := deref_mut_back s3
          let s7 := alloc.vec.Vec.deref point1
          let v ← joined e.E.Insts.CoreMarkerCopy s6 s7
          ok (core.result.Result.Ok (v, claim3), tr4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec e.E) × e.E) (core.convert.FromSame Refusal)
              residual
          ok (r4, tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec e.E) × e.E) (core.convert.FromSame Refusal)
            residual
        ok (r3, tr3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec e.E) × e.E) (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec e.E) × e.E) (core.convert.FromSame Refusal) residual
    ok (r1, tr)

/-- [aggregate_flat_verify_registered::link::table]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.table
  (tr : transcript.whole.Reader) (c : link.tree.Leaves) (digested : Bool) :
  Result ((core.result.Result ((alloc.vec.Vec e.E) × e.E × (Option
    transcript.whole.Map)) Refusal) × transcript.whole.Reader)
  := do
  let (r, tr1) ← link.leaf_rounds tr c
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (point, claim) := val
    if digested
    then
      let (map, tr2) ← transcript.whole.Reader.draw_map tr1
      let claim1 ← transcript.whole.Map.of map claim
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut point)
      let (r1, tr3, s1, claim2) ← link.tree.eq_rounds 2#usize tr2 s claim1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let point1 := deref_mut_back s1
        ok (core.result.Result.Ok (point1, claim2, some map), tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec e.E) × e.E × (Option transcript.whole.Map))
            (core.convert.FromSame Refusal) residual
        ok (r2, tr3)
    else ok (core.result.Result.Ok (point, claim, none), tr1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec e.E) × e.E × (Option transcript.whole.Map))
        (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::link::draw_generators]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.draw_generators_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (eta : Array e.E 14#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (Array e.E 14#usize)) (oracle.plain.keyed.Chain ×
    (Slice Std.U64) × (Array e.E 14#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tr.chain, tr.rest, eta))
  | some t =>
    let (e1, tr1) ← transcript.whole.Reader.draw_whole tr
    let a ← Array.update eta t e1
    ok (cont (iter1, tr1, a))

/-- [aggregate_flat_verify_registered::link::draw_generators]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.draw_generators_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (eta : Array e.E 14#usize) :
  Result (oracle.plain.keyed.Chain × (Slice Std.U64) × (Array e.E 14#usize))
  := do
  loop
    (fun (iter1, tr1, eta1) => link.draw_generators_loop.body iter1 tr1 eta1)
    (iter, tr, eta)

/-- [aggregate_flat_verify_registered::link::draw_generators]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.draw_generators
  (tr : transcript.whole.Reader) (count : Std.Usize) :
  Result ((Array e.E 14#usize) × transcript.whole.Reader)
  := do
  let e1 ← e.E.ONE
  let eta := Array.repeat 14#usize e1
  let (c, s, eta1) ←
    link.draw_generators_loop { start := 0#usize, «end» := count } tr eta
  ok (eta1, { chain := c, rest := s })

/-- [aggregate_flat_verify_registered::link::draw_roots]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.draw_roots
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.whole.Reader)
  (r : Std.Usize) (grind : Std.U32) (digested : Bool) (run1 : T0) :
  Result ((core.result.Result (link.plain.Generators × (alloc.vec.Vec e.E))
    Refusal) × transcript.whole.Reader)
  := do
  let (r1, tr1) ← transcript.whole.Reader.grind tr grind
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if digested
    then
      let i ← link.ROW_WORDS
      let (eta, tr2) ← link.draw_generators tr1 i
      let (row, tr3) ← transcript.whole.Reader.draw_es tr2 r
      let g ← link.plain.Generators.of runRunnerInst eta true run1
      ok (core.result.Result.Ok (g, row), tr3)
    else
      let (eta, tr2) ← link.draw_generators tr1 fq.DEGREE
      let (row, tr3) ← transcript.whole.Reader.draw_es tr2 r
      let g ← link.plain.Generators.of runRunnerInst eta false run1
      ok (core.result.Result.Ok (g, row), tr3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (link.plain.Generators × (alloc.vec.Vec e.E)) (core.convert.FromSame
        Refusal) residual
    ok (r2, tr1)

/-- [aggregate_flat_verify_registered::link::trees]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.trees
  (tr : transcript.whole.Reader) (height : Std.Usize) (roots : link.tree.Level)
  :
  Result ((core.result.Result (link.tree.Bits × link.tree.Leaves) Refusal) ×
    transcript.whole.Reader)
  := do
  let (r, tr1) ← link.tree.dense tr height roots
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => link.tree.bot tr1 val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (link.tree.Bits × link.tree.Leaves) (core.convert.FromSame Refusal)
        residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::link::{aggregate_flat_verify_registered::link::Share<T>}::of_planes]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.Share.of_planes
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (parts : alloc.vec.Vec planes.Part) (shape : link.Shape)
  (point : link.Point T) (weights1 : Slice T) :
  Result (link.Share T)
  := do
  let v ← alloc.slice.Slice.to_vec coremarkerCopyInst.cloneInst weights1
  let v1 ← link.Point.entry coremarkerCopyInst point shape
  ok { parts, weights := v, entry := v1 }

/-- [aggregate_flat_verify_registered::link::weighed]: loop body 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.weighed_loop.body
  (parts : Slice planes.Part) (weights1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let p ← Slice.index_usize parts i
    if p.segment >= weights1
    then ok (cont (iter1, false))
    else ok (cont (iter1, all))

/-- [aggregate_flat_verify_registered::link::weighed]: loop 0:
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (parts : Slice planes.Part)
  (weights1 : Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => link.weighed_loop.body parts weights1 iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::link::weighed]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.weighed
  (parts : Slice planes.Part) (weights1 : Std.Usize) : Result Bool := do
  let i := Slice.len parts
  link.weighed_loop { start := 0#usize, «end» := i } parts weights1 true

/-- [aggregate_flat_verify_registered::link::{aggregate_flat_verify_registered::link::Side}::of_block]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.Side.of_block
  (shape : link.Shape) (point : Slice e.E) (ring : link.Share fq.F)
  (digest : link.Share fp.Fp) :
  Result link.Side
  := do
  let i ← link.Shape.high shape
  let block ← 6#usize + i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) point { «end» := 2#usize }
  let i1 ← link.LOG_BLOCKS
  let i2 ← block + i1
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) point { start := block, «end» := i2 }
  let v ← joined e.E.Insts.CoreMarkerCopy s s1
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) point { start := 2#usize, «end» := block }
  let v1 ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone s2
  let i3 ← link.Shape.groups shape
  let i4 ← 2#usize * i3
  ok { plane := v, entry := v1, vectors := i4, ring, digest }

/-- [aggregate_flat_verify_registered::link::{aggregate_flat_verify_registered::link::Side}::sums]:
    Source: 'aggregate/flat-verify/src/link.rs' -/
def _root_.aggregate_flat_verify_registered.link.Side.sums
  {T0 : Type} (runRunnerInst : run.Runner T0) (self : link.Side) (run1 : T0)
  (generators : link.plain.Generators) :
  Result (core.result.Result (Array e.E 2#usize) Refusal)
  := do
  let s := alloc.vec.Vec.deref self.ring.parts
  let i := alloc.vec.Vec.len self.ring.weights
  let ring ← link.weighed s i
  let (s1, b) ←
    if ring
    then
      do
      let s2 := alloc.vec.Vec.deref self.digest.parts
      let i1 := alloc.vec.Vec.len self.digest.weights
      let b1 ← link.weighed s2 i1
      ok (self.digest, b1)
    else ok (self.digest, false)
  let r ← need b check.Check.Unweighed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    link.plain.sums runRunnerInst { self with digest := s1 } run1 generators
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array e.E 2#usize) (core.convert.FromSame Refusal) residual

end aggregate_flat_verify_registered
